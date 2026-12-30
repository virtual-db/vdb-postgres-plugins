/*
 * vdb.c: the PostgreSQL side of VDB for Postgres.
 *
 * Loads into a stock PostgreSQL 18. Changed rows are ordinary heap rows in the
 * client's own table; each mirrored table has a companion list of touched
 * Source rows, vdb.t_<oid>. This file relays: it asks the Go program (vdb-core
 * inside) for every Source row, every write and every lock on a Source row,
 * and carries out the storage steps Go asks for, with PostgreSQL's own
 * functions: while Go works on a request, or listed in its answer. A write
 * says what Go needs to know to decide it (who holds the row, what is asked
 * of each unique index), so it normally takes one message. The rows of a
 * statement that writes many go together, on terms Go has given for the table
 * (see "writes in batches"). No merge or write rule is here.
 */
#include "postgres.h"
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#include "access/genam.h"
#include "access/heapam.h"
#include "access/htup_details.h"
#include "access/nbtree.h"
#include "access/relscan.h"
#include "access/tableam.h"
#include "access/twophase.h"
#include "access/xact.h"
#include "catalog/heap.h"
#include "catalog/pg_inherits.h"
#include "catalog/index.h"
#include "catalog/namespace.h"
#include "catalog/objectaccess.h"
#include "catalog/pg_am.h"
#include "catalog/pg_class.h"
#include "catalog/pg_database.h"
#include "catalog/pg_proc.h"
#include "catalog/pg_type.h"
#include "commands/dbcommands.h"
#include "commands/trigger.h"
#include "common/hashfn.h"
#include "executor/executor.h"
#include "executor/nodeIndexscan.h"
#include "catalog/pg_collation.h"
#include "nodes/makefuncs.h"
#include "lib/bloomfilter.h"
#include "lib/ilist.h"
#include "libpq/libpq-be.h"
#include "libpq/pqformat.h"
#include "miscadmin.h"
#include "nodes/execnodes.h"
#include "nodes/nodeFuncs.h"
#include "nodes/plannodes.h"
#include "optimizer/optimizer.h"
#include "optimizer/plancat.h"
#include "parser/analyze.h"
#include "parser/parser.h"
#include "rewrite/rewriteHandler.h"
#include "rewrite/rewriteManip.h"
#include "tcop/pquery.h"
#include "tcop/tcopprot.h"
#include "commands/defrem.h"
#include "commands/tablecmds.h"
#include "tcop/utility.h"
#include "utils/portal.h"
#include "storage/bufmgr.h"
#include "storage/dsm_registry.h"
#include "storage/latch.h"
#include "storage/lmgr.h"
#include "storage/predicate.h"
#include "storage/proc.h"
#include "storage/procarray.h"
#include "utils/builtins.h"
#include "utils/array.h"
#include "utils/datum.h"
#include "utils/float.h"
#include "utils/fmgroids.h"
#include "utils/guc.h"
#include "utils/hsearch.h"
#include "utils/inval.h"
#include "utils/lsyscache.h"
#include "utils/partcache.h"
#include "utils/memutils.h"
#include "utils/rel.h"
#include "utils/ruleutils.h"
#include "utils/snapmgr.h"
#include "utils/syscache.h"
#include "utils/timestamp.h"
#include "utils/wait_event.h"

PG_MODULE_MAGIC;
PG_FUNCTION_INFO_V1(vdb_heap_handler);
PG_FUNCTION_INFO_V1(vdb_requests);
PG_FUNCTION_INFO_V1(vdb_load);

static TableAmRoutine vam;
static const TableAmRoutine *heap;
static IndexAmRoutine nbt, vbt;
static char *sock_path;
static bool touched_xact;
static bool want_merged;		/* a vdb.records.merged handler is attached */
static bool want_writes;		/* one may refuse a write that is already stored */
static bool client;				/* this is a client's session, and Go knows it */
static bool want_sizes;			/* Go has a limit on what VDB stores */
static int	client_token;			/* it came through the VDB program under this number */
static get_relation_info_hook_type prev_relinfo;
static bool local_text_order;	/* the Source orders texts differently */
static ExecutorRun_hook_type prev_run;

#define SRC_BIT 0x80000000u		/* Source rows use the upper half of the block range */
#define is_src(t) ((ItemPointerGetBlockNumberNoCheck(t) & SRC_BIT) != 0 && !ItemPointerIndicatesMovedPartitions(t))
#define WHOLE_TABLE "\001all"	/* the touched entry a TRUNCATE leaves */
#define EVERY_ROW "\001del"	/* and a DELETE of every row; snapshots see it like any other change */

/* Permanent user tables; the first callback for any other points it back at heap. */
static bool
is_vdb(Relation r)
{
	static Oid	vdbns = InvalidOid,
				vdbdb = InvalidOid;
	bool		ours = r->rd_id >= FirstNormalObjectId &&
		(r->rd_rel->relkind == RELKIND_RELATION || r->rd_rel->relkind == RELKIND_MATVIEW) &&
		r->rd_rel->relpersistence == RELPERSISTENCE_PERMANENT;

	if (ours && vdbdb != MyDatabaseId && IsTransactionState())
	{
		vdbns = get_namespace_oid("vdb", true);
		if (OidIsValid(vdbns))
			vdbdb = MyDatabaseId;
	}
	if (ours && OidIsValid(vdbns) && r->rd_rel->relnamespace == vdbns)
		ours = false;
	if (!ours)
		r->rd_tableam = heap;
	return ours;
}

/* the answers of touched_oid(), which is asked for every row */
#define NLISTS 256
static struct
{
	Oid			rel,
				oid;
	char		kind;
}			lists[NLISTS];

/* the companion list, or InvalidOid for a table created by a client */
static Oid
touched_oid(Oid rel, char kind)
{
	char		n[NAMEDATALEN];
	int			at = (rel * 2 + (kind == 't')) % NLISTS;
	Oid			ns,
				oid;

	if (lists[at].rel == rel && lists[at].kind == kind)
		return lists[at].oid;
	ns = get_namespace_oid("vdb", true);
	snprintf(n, sizeof(n), "%c_%u", kind, rel);
	oid = OidIsValid(ns) ? get_relname_relid(n, ns) : InvalidOid;
	lists[at].rel = rel;
	lists[at].kind = kind;
	lists[at].oid = oid;
	return oid;
}

static void
lists_cb(Datum arg, int cacheid, uint32 hash)
{
	memset(lists, 0, sizeof(lists));
}

static bool
mirrored(Relation r)
{
	return OidIsValid(touched_oid(r->rd_id, 't'));
}

/* ---- the socket ---- */
static int	sock = -1;
static StringInfoData in;
static uint32 reqno;
static bool in_rpc;
static bool sent_cancel;
static bool commit_waits;		/* a plug-in may refuse this transaction's commit */
static int	unread;				/* answers of requests nobody waited for */

/* what the request being served is about; storage steps act on it */
typedef struct
{
	Relation	rel;
	Snapshot	snap;
	Snapshot	crosscheck;
	CommandId	cid;
	TupleTableSlot *slot;
	int			options;
	struct BulkInsertStateData *bi;
	bool		speculative;
	uint32		token;
	bool		moved;			/* the row goes to another partition */
	TM_FailureData *f;
	LockTupleMode *lm;
	TU_UpdateIndexes *ui;
	TM_Result	res;
	int			ndirty;
	uint64		dirtyh[64];
	TransactionId dirtyx[64];
}			Cur;
static Cur cur;

static void step(StringInfo out);
static void flush(void);
static void flush_as(bool settled);
static void stored(void);
static bool open_write;			/* Go waits to hear that a write stands, before it raises its event */
static ErrorContextCallback *open_context;	/* where it was made */
static int	open_trigger;
static bool for_index;			/* the next request is part of an index check of the row just stored */
static bool excluding;			/* the last scan looked for a conflict with an exclusion constraint */
static int	depth;				/* of statements that run inside one another */

static int
trigger_depth(void)
{
	return DatumGetInt32(DirectFunctionCall1(pg_trigger_depth, (Datum) 0));
}

/*
 * Is this a function's doing that the statement of the last write calls? It may
 * be one that an index uses, and then the row does not have all its entries yet.
 * Such a function reads at most. PostgreSQL has no other sign of it than the
 * context that every language adds to its errors. A trigger comes later, or
 * before the next row.
 */
static bool
inside_write(void)
{
	if (!open_write || error_context_stack == open_context || trigger_depth() != open_trigger)
		return false;
	for (ErrorContextCallback *c = error_context_stack; c; c = c->previous)
		if (c == open_context)
			return true;
	return open_context == NULL;
}
static int	batched_rows(void);
static bool flush_quietly(void);
static int	answer(bool aborts);
static void refuse(void);
static char *outtext(Oid type, Datum v);
static void drain(void);

static bool
io(char *p, size_t n, bool wr)
{
	static char early[8192];	/* what came along with the last answer */
	static size_t from,
				to;

	while (n > 0)
	{
		ssize_t		k;

		if (!wr && to > from)
		{
			k = Min(n, to - from);
			memcpy(p, early + from, k);
			from += k;
			p += k;
			n -= k;
			continue;
		}
		if (!wr)
		{
			/* a cancel goes to Go, which stops the Source query and answers */
			if (InterruptPending && (QueryCancelPending || ProcDiePending) && !sent_cancel)
			{
				char		x[9];
				uint32		v = pg_hton32(5),
							q = pg_hton32(reqno);

				memcpy(x, &v, 4);
				x[4] = 'X';
				memcpy(x + 5, &q, 4);
				sent_cancel = true;
				if (write(sock, x, 9) != 9)
					return false;
			}
			if (n >= sizeof(early))
				k = recv(sock, p, n, MSG_DONTWAIT);
			else if ((k = recv(sock, early, sizeof(early), MSG_DONTWAIT)) > 0)
			{
				from = 0;
				to = k;
				continue;
			}
			if (k < 0 && (errno == EAGAIN || errno == EWOULDBLOCK))
			{
				ResourceOwner was = CurrentResourceOwner;

				/* that of a transaction block that has failed takes nothing more */
				CurrentResourceOwner = NULL;
				(void) WaitLatchOrSocket(MyLatch, WL_LATCH_SET | WL_SOCKET_READABLE | WL_EXIT_ON_PM_DEATH, sock, 0, PG_WAIT_EXTENSION);
				CurrentResourceOwner = was;
				ResetLatch(MyLatch);
				continue;
			}
		}
		else
			k = write(sock, p, n);
		if (k < 0 && errno == EINTR)
			continue;
		if (k <= 0)
			return false;
		p += k;
		n -= k;
	}
	return true;
}

static void
gone(void)
{
	in_rpc = true;				/* so that ending the transaction asks nothing more */
	ereport(FATAL, (errcode(ERRCODE_CONNECTION_FAILURE), errmsg("the VDB program is gone")));
}

static void
put(StringInfo b)
{
	uint32		n = pg_hton32(b->len - 4);

	memcpy(b->data, &n, 4);
	if (!io(b->data, b->len, true))
		gone();
}

static void
frame(StringInfo b, char op)
{
	initStringInfo(b);
	pq_sendint32(b, 0);
	pq_sendbyte(b, op);
}

static void
sbytes(StringInfo b, const char *s, int n)
{
	if (!s)
	{
		pq_sendint32(b, -1);
		return;
	}
	pq_sendint32(b, n);
	appendBinaryStringInfo(b, s, n);
}

static void
sstr(StringInfo b, const char *s)
{
	sbytes(b, s, s ? strlen(s) : 0);
}

static char *
gbytes(int *len)
{
	int			n = pq_getmsgint(&in, 4);
	char	   *p;

	if (len)
		*len = n;
	if (n < 0)
		return NULL;
	p = palloc(n + 1);			/* keys hold zero bytes */
	memcpy(p, pq_getmsgbytes(&in, n), n);
	p[n] = 0;
	return p;
}
#define gstr() gbytes(NULL)

static void
get(void)
{
	uint32		n;

	if (!io((char *) &n, 4, false))
		gone();
	n = pg_ntoh32(n);
	if (!in.data)
	{
		MemoryContext o = MemoryContextSwitchTo(TopMemoryContext);

		initStringInfo(&in);
		MemoryContextSwitchTo(o);
	}
	else if (in.maxlen > 8 * 1024 * 1024 && n < 1024 * 1024)
	{
		in.data = repalloc(in.data, 1024 * 1024);	/* one large answer was enough */
		in.maxlen = 1024 * 1024;
	}
	resetStringInfo(&in);
	enlargeStringInfo(&in, n);
	if (!io(in.data, n, false))
		gone();
	in.len = n;
}

/*
 * The first message. When a client logs in, Go runs vdb.connection.opened, and
 * a plug-in may refuse the client. Clients come through Go, which gives each a
 * number. A session without one is VDB's own, and no plug-in hears of it.
 */
static void
hello_as(Port *login)
{
	struct sockaddr_un a = {.sun_family = AF_UNIX};
	StringInfoData b;
	int			f;

	strlcpy(a.sun_path, sock_path, sizeof(a.sun_path));
	sock = socket(AF_UNIX, SOCK_STREAM, 0);
	if (connect(sock, (struct sockaddr *) &a, sizeof(a)) != 0)
		ereport(FATAL, (errmsg("cannot reach the VDB program: %m")));
	frame(&b, 'H');
	pq_sendint32(&b, MyProcPid);
	sstr(&b, login ? login->database_name : get_database_name(MyDatabaseId));
	sstr(&b, login ? login->user_name : MyProcPort && MyProcPort->user_name ? MyProcPort->user_name : "");
	pq_sendint32(&b, login ? client_token : 0);
	put(&b);
	get();
	f = pq_getmsgbyte(&in);
	if (f & 4)
	{
		in_rpc = true;
		ereport(FATAL, (errcode(ERRCODE_INVALID_AUTHORIZATION_SPECIFICATION), errmsg("%s", gstr())));
	}
	want_merged = (f & 1) != 0;
	want_writes = (f & 8) != 0;
	want_sizes = (f & 16) != 0;
	client = login && client_token != 0;
}
#define hello() hello_as(NULL)

/*
 * Send a request and serve the storage steps Go asks for until the final
 * answer, which stays in "in". An error in a step (cancel, deadlock, lock
 * timeout) is told to Go first, so both sides give up the request together.
 */
static int
rpc(StringInfo b)
{
	bool		aborts = b->data[4] == 'A';

	Assert(!in_rpc);
	put(b);
	pfree(b->data);
	return answer(aborts);
}

static int
answer(bool aborts)
{
	int			st;
	bool		failed = false;
	ErrorData  *err = NULL;
	MemoryContext cxt = CurrentMemoryContext;
	char	   *early = NULL,
			   *earlymsg = NULL;

	in_rpc = true;
	sent_cancel = false;
	for (; unread > 0; unread--)
	{
		get();
		if (pq_getmsgbyte(&in) == 'E')
		{
			if (!early && !aborts)	/* an abort goes on whatever happened before */
			{
				early = gstr();
				earlymsg = gstr();
			}
		}
		else if (in.cursor < in.len)
			commit_waits = pq_getmsgbyte(&in);	/* the answer to 'B' */
	}
	for (;;)
	{
		StringInfoData out;

		get();
		st = pq_getmsgbyte(&in);
		if (st != 'c')
			break;
		frame(&out, 'r');
		if (failed)
			out.data[4] = 'e';
		else
		{
			ResourceOwner ro = CurrentResourceOwner;

			PG_TRY();
			{
				step(&out);
			}
			PG_CATCH();
			{
				MemoryContextSwitchTo(cxt);
				err = CopyErrorData();
				if (err->elevel >= FATAL)
					PG_RE_THROW();
				FlushErrorState();
				CurrentResourceOwner = ro;
				failed = true;
				resetStringInfo(&out);
				pq_sendint32(&out, 0);
				pq_sendbyte(&out, 'e');
			}
			PG_END_TRY();
		}
		put(&out);
		pfree(out.data);
	}
	in_rpc = false;
	if (failed)
		ReThrowError(err);
	if (st == 'E' || early)
	{
		char	   *code = early ? early : gstr();
		char	   *msg = early ? earlymsg : gstr();

		CHECK_FOR_INTERRUPTS();
		ereport(ERROR, (errcode(MAKE_SQLSTATE(code[0], code[1], code[2], code[3], code[4])), errmsg("%s", msg)));
	}
	return st;
}

/* ---- encoding ---- */
static void
stid(StringInfo b, ItemPointer t)
{
	pq_sendint32(b, ItemPointerGetBlockNumberNoCheck(t));
	pq_sendint16(b, ItemPointerGetOffsetNumberNoCheck(t));
}

static void
gtid(ItemPointer t)
{
	BlockNumber bl = pq_getmsgint(&in, 4);

	ItemPointerSet(t, bl, pq_getmsgint(&in, 2));
}

/* send a request whose answer says nothing; it is read before the next one's */
static void
post(StringInfo b)
{
	put(b);
	pfree(b->data);
	unread++;
}

static void
post_simple(char op)
{
	StringInfoData b;

	frame(&b, op);
	pq_sendint32(&b, 0);
	post(&b);
}

static int	nsub;
static SubTransactionId subs[256];

static void
simple(char op, uint32 v)
{
	StringInfoData b;

	frame(&b, op);
	pq_sendint32(&b, v);
	rpc(&b);
	resetStringInfo(&in);
}

/*
 * What Go tells statements apart by. While the scans of an earlier statement
 * are read to their end, their requests still belong to that one.
 */
static TimestampTz stmt_of;
#define stmt_now() (stmt_of ? stmt_of : GetCurrentStatementStartTimestamp())

/* the transaction's header: Go opens or renews its Source snapshot by it */
static void
rq(StringInfo b, char op)
{
	bool		settled = !for_index && op != 'P' && op != 'K' && (strchr("IUDETWL", op) || !inside_write());

	for_index = false;
	if (op != 'W')
		flush_as(settled);		/* everything reaches Go in the order it happened */
	drain();
	if (sock < 0)
		hello();
	if (!touched_xact)
	{
		touched_xact = true;
		frame(b, 'B');
		pq_sendbyte(b, IsolationUsesXactSnapshot());
		pq_sendbyte(b, XactReadOnly);
		post(b);
		for (int i = 0; i < nsub; i++)
			simple('s', subs[i]);
	}
	frame(b, op);
	pq_sendint32(b, ++reqno);
	pq_sendint64(b, stmt_now());
}

/*
 * What Go is told of a table or an index does not change from row to row. Any
 * change of a table, an index or a schema's name empties this.
 */
#define NDESC 64
#define MAX_UNIQUE 32
typedef struct
{
	Oid			oid;
	bool		usable;			/* the table itself allows batches */
	uint8		may;			/* what Go allows: 1 inserts, 2 updates, 4 deletes */
	int			rows,
				bytes;			/* a full batch */
	int			nident;			/* the columns that identify the Source row of a stored one */
	uint16		ident[INDEX_MAX_KEYS];
}			Terms;				/* see "writes in batches" */
static Terms terms[NDESC];
static struct
{
	Oid			oid;
	double		rows,			/* on the Source, for the planner */
				pages;
}			est[NDESC];
static struct
{
	Oid			oid;
	int			len;
	char	   *data;
}			descs[NDESC];
static MemoryContext desc_cxt;
static bool desc_stale;

static void
desc_reset(void)
{
	if (!desc_cxt)
		desc_cxt = AllocSetContextCreate(TopMemoryContext, "vdb descriptions", ALLOCSET_DEFAULT_SIZES);
	MemoryContextReset(desc_cxt);
	memset(descs, 0, sizeof(descs));
	memset(terms, 0, sizeof(terms));
	memset(est, 0, sizeof(est));
	desc_stale = false;
}

static void
desc_rel_cb(Datum arg, Oid relid)
{
	desc_stale = true;
}

static void
desc_sys_cb(Datum arg, int cacheid, uint32 hash)
{
	desc_stale = true;
}

static void
describe(StringInfo b, Relation r, void (*write) (StringInfo, Relation))
{
	int			at = r->rd_id % NDESC;
	StringInfoData d;

	if (!desc_stale && desc_cxt && descs[at].oid == r->rd_id)
	{
		appendBinaryStringInfo(b, descs[at].data, descs[at].len);
		return;
	}
	if (desc_stale || !desc_cxt)
		desc_reset();
	initStringInfo(&d);
	write(&d, r);
	appendBinaryStringInfo(b, d.data, d.len);
	if (!desc_stale)			/* no news while it was written */
	{
		descs[at].oid = InvalidOid;
		descs[at].data = MemoryContextAlloc(desc_cxt, d.len);
		memcpy(descs[at].data, d.data, d.len);
		descs[at].len = d.len;
		descs[at].oid = r->rd_id;
	}
	pfree(d.data);
}

/*
 * What the Source calls a mirrored table and its columns, noted in vdb.source
 * when the schema was copied. Columns go by position: a column that was dropped
 * and added again under the same name is another one.
 */
static void
s_names(StringInfo b, Relation r)
{
	Oid			ns = get_namespace_oid("vdb", false);
	Relation	t = table_open(get_relname_relid("source", ns), AccessShareLock);
	ScanKeyData k;
	SysScanDesc scan;
	HeapTuple	h;
	Datum	   *cols;
	bool	   *nulls,
				nul;
	int			n;

	t->rd_tableam = heap;
	ScanKeyInit(&k, 1, BTEqualStrategyNumber, F_OIDEQ, ObjectIdGetDatum(r->rd_id));
	scan = systable_beginscan(t, get_relname_relid("source_rel", ns), true, SnapshotSelf, 1, &k);	/* a transaction's own snapshot would leave predicate locks */
	h = systable_getnext(scan);
	if (!HeapTupleIsValid(h))
		ereport(ERROR, (errmsg("the name of table \"%s\" on the Source is not known", RelationGetRelationName(r))));
	sstr(b, NameStr(*DatumGetName(heap_getattr(h, 2, RelationGetDescr(t), &nul))));
	sstr(b, NameStr(*DatumGetName(heap_getattr(h, 3, RelationGetDescr(t), &nul))));
	deconstruct_array(DatumGetArrayTypeP(heap_getattr(h, 4, RelationGetDescr(t), &nul)), NAMEOID, NAMEDATALEN, false, TYPALIGN_CHAR, &cols, &nulls, &n);
	for (int i = 0; i < RelationGetNumberOfAttributes(r); i++)
		sstr(b, i < n && !nulls[i] ? NameStr(*DatumGetName(cols[i])) : NULL);
	/* what the Source's rows have in a column that was added in VDB */
	for (int i = 0; i < RelationGetNumberOfAttributes(r); i++)
	{
		Form_pg_attribute a = TupleDescAttr(RelationGetDescr(r), i);
		Datum		v = 0;

		nul = true;
		if (!a->attisdropped)
			v = getmissingattr(RelationGetDescr(r), i + 1, &nul);
		sstr(b, nul ? NULL : outtext(a->atttypid, v));
	}
	systable_endscan(scan);
	table_close(t, NoLock);
}

static void
s_table(StringInfo b, Relation r)
{
	TupleDesc	d = RelationGetDescr(r);
	Bitmapset  *pk = RelationGetIndexAttrBitmap(r, INDEX_ATTR_BITMAP_PRIMARY_KEY);
	Bitmapset  *uk = RelationGetIndexAttrBitmap(r, INDEX_ATTR_BITMAP_KEY);

	pq_sendint32(b, r->rd_id);
	pq_sendbyte(b, mirrored(r));
	sstr(b, get_namespace_name(r->rd_rel->relnamespace));
	sstr(b, RelationGetRelationName(r));
	pq_sendint32(b, d->natts);
	for (int i = 0; i < d->natts; i++)
	{
		Form_pg_attribute a = TupleDescAttr(d, i);
		int			k = i + 1 - FirstLowInvalidHeapAttributeNumber;

		sstr(b, a->attisdropped ? NULL : NameStr(a->attname));
		pq_sendbyte(b, bms_is_member(k, pk) | (bms_is_member(k, uk) << 1));
	}
	if (mirrored(r))
		s_names(b, r);
}

/* every table request starts with the table: its name, columns and keys */
/*
 * ---- tables that a client creates, changes or drops ----
 * PostgreSQL calls access_hook() in the middle of the statement, when the table
 * may be half done. So it is only noted, and Go hears of it at the end of the
 * statement, before a savepoint, a commit or the first request about the table.
 */
static List *redefined;			/* tables, indexes as their tables */
static List *dropped;

static void
redefined_say(Relation r)
{
	StringInfoData b;

	redefined = list_delete_oid(redefined, r->rd_id);
	if (!is_vdb(r))
		return;
	rq(&b, 'd');
	describe(&b, r, s_table);
	rpc(&b);
}

static void
ddl_say(void)
{
	List	   *all = NIL;
	ListCell   *l;

	while (dropped)
	{
		StringInfoData b;
		Oid			rel = linitial_oid(dropped);

		dropped = list_delete_first(dropped);
		rq(&b, 'u');
		pq_sendint32(&b, rel);
		rpc(&b);
	}
	/* an index stands for its table, which is said once */
	foreach(l, redefined)
	{
		Oid			rel = lfirst_oid(l);

		if (get_rel_relkind(rel) == RELKIND_INDEX)
			rel = IndexGetRelation(rel, true);
		if (OidIsValid(rel))
			all = list_append_unique_oid(all, rel);
	}
	list_free(redefined);
	redefined = NIL;
	foreach(l, all)
	{
		Relation	r = try_relation_open(lfirst_oid(l), AccessShareLock);

		if (!r)
			continue;
		if (r->rd_rel->relkind == RELKIND_RELATION || r->rd_rel->relkind == RELKIND_MATVIEW)
			redefined_say(r);
		/* the statement holds its own lock; this one must not show in pg_locks */
		relation_close(r, AccessShareLock);
	}
}

static void
ddl_forget(void)
{
	list_free(redefined);
	list_free(dropped);
	redefined = dropped = NIL;
}

static void
ddl_note(List **l, Oid rel)
{
	MemoryContext was;

	if (!client || rel < FirstNormalObjectId || list_member_oid(*l, rel))
		return;
	was = MemoryContextSwitchTo(TopMemoryContext);
	*l = lappend_oid(*l, rel);
	MemoryContextSwitchTo(was);
}

/* a view, routine or trigger: vdb-core's catalog has its statement */
static void
object_put(const char *kind, bool gone, char *ns, char *name, const char *text)
{
	StringInfoData b;

	rq(&b, 'j');
	sstr(&b, kind);
	pq_sendbyte(&b, gone);
	sstr(&b, ns);
	sstr(&b, name);
	sstr(&b, text);
	rpc(&b);
}

static void
object_named(const char *kind, bool gone, List *names, const char *text)
{
	char	   *name,
			   *ns;

	DeconstructQualifiedName(names, &ns, &name);
	if (!ns)
	{
		List	   *path = fetch_search_path(false);

		ns = path ? get_namespace_name(linitial_oid(path)) : "";
	}
	object_put(kind, gone, ns, name, text);
}

static void
object_say(PlannedStmt *p, const char *text)
{
	Node	   *n = p->utilityStmt;
	int			from = p->stmt_location,
				len = p->stmt_len;

	if (!IsA(n, ViewStmt) && !IsA(n, CreateFunctionStmt) && !IsA(n, CreateTrigStmt) && !IsA(n, DropStmt))
		return;
	text = CleanQuerytext(text, &from, &len);
	text = pnstrdup(text, len);
	if (IsA(n, ViewStmt))
	{
		Oid			v = RangeVarGetRelid(((ViewStmt *) n)->view, NoLock, true);

		if (OidIsValid(v) && get_rel_persistence(v) == RELPERSISTENCE_PERMANENT)
			object_put("view", false, get_namespace_name(get_rel_namespace(v)), get_rel_name(v), text);
	}
	else if (IsA(n, CreateFunctionStmt))
		object_named(((CreateFunctionStmt *) n)->is_procedure ? "procedure" : "function", false, ((CreateFunctionStmt *) n)->funcname, text);
	else if (IsA(n, CreateTrigStmt))
	{
		Oid			t = RangeVarGetRelid(((CreateTrigStmt *) n)->relation, NoLock, true);

		if (OidIsValid(t))
			object_put("trigger", false, get_namespace_name(get_rel_namespace(t)), ((CreateTrigStmt *) n)->trigname, text);
	}
	else
	{
		DropStmt   *d = (DropStmt *) n;
		const char *kind = d->removeType == OBJECT_VIEW ? "view" : d->removeType == OBJECT_FUNCTION ? "function" :
			d->removeType == OBJECT_PROCEDURE ? "procedure" : d->removeType == OBJECT_TRIGGER ? "trigger" : NULL;
		ListCell   *l;

		if (!kind)
			return;
		foreach(l, d->objects)
		{
			if (IsA(lfirst(l), ObjectWithArgs))
				object_named(kind, true, ((ObjectWithArgs *) lfirst(l))->objname, text);
			else if (d->removeType == OBJECT_TRIGGER)
			{					/* [schema.]table.trigger */
				List	   *names = lfirst(l);

				object_put(kind, true, list_length(names) > 2 ? strVal(linitial(names)) : "public", strVal(llast(names)), text);
			}
			else
				object_named(kind, true, lfirst(l), text);
		}
	}
}

static object_access_hook_type prev_access;

static void
access_hook(ObjectAccessType a, Oid class, Oid obj, int sub, void *arg)
{
	if (prev_access)
		prev_access(a, class, obj, sub, arg);
	if (!client || in_rpc)
		return;
	if (class == DatabaseRelationId && a == OAT_DROP)
	{
		StringInfoData b;
		char	   *name = get_database_name(obj);

		rq(&b, 'v');
		sstr(&b, name);
		rpc(&b);
	}
	if (class != RelationRelationId)
		return;
	if (a == OAT_POST_CREATE || a == OAT_POST_ALTER)
		ddl_note(&redefined, obj);
	else if (a == OAT_DROP && sub == 0)
	{
		char		kind = get_rel_relkind(obj);

		redefined = list_delete_oid(redefined, obj);
		if (kind == RELKIND_INDEX)
			ddl_note(&redefined, IndexGetRelation(obj, true));
		else if ((kind == RELKIND_RELATION || kind == RELKIND_MATVIEW) && get_rel_persistence(obj) == RELPERSISTENCE_PERMANENT)
			ddl_note(&dropped, obj);
	}
}

/* what a table's rows take on disk */
static void
size_say(Relation r)
{
	static Oid	last;
	static uint64 was;
	uint64		n = (uint64) RelationGetNumberOfBlocks(r) * BLCKSZ;
	StringInfoData b;

	if (OidIsValid(r->rd_rel->reltoastrelid))
	{
		Relation	t = table_open(r->rd_rel->reltoastrelid, AccessShareLock);

		n += (uint64) RelationGetNumberOfBlocks(t) * BLCKSZ;
		table_close(t, AccessShareLock);
	}
	if (last == r->rd_id && was == n)
		return;
	last = r->rd_id;
	was = n;
	frame(&b, 'z');
	pq_sendint32(&b, r->rd_id);
	pq_sendint64(&b, n);
	put(&b);
	pfree(b.data);
}

static void
rq_rel(StringInfo b, char op, Relation r)
{
	if (want_sizes && strchr("IUOT", op))
		size_say(r);
	if (redefined && list_member_oid(redefined, r->rd_id))
		redefined_say(r);
	rq(b, op);
	describe(b, r, s_table);
	cur.rel = r;
}

/*
 * How a built-in type's values are written and read: looked up once, not for
 * each value. The functions of built-in types never change.
 */
#define NTYPE 128
typedef struct
{
	Oid			type;
	Oid			param;
	FmgrInfo	out,
				in;
}			TypeIO;

static TypeIO *
type_io(Oid type)
{
	static TypeIO types[NTYPE];
	TypeIO	   *t = &types[type % NTYPE];
	Oid			f,
				param;
	bool		vl;

	if (type >= FirstNormalObjectId)
		return NULL;
	if (t->type != type)
	{
		t->type = InvalidOid;
		getTypeOutputInfo(type, &f, &vl);
		fmgr_info_cxt(f, &t->out, TopMemoryContext);
		getTypeInputInfo(type, &f, &param);
		fmgr_info_cxt(f, &t->in, TopMemoryContext);
		t->param = param;
		t->type = type;
	}
	return t;
}

/* values cross in one fixed text form, whatever the client's session uses */
static int
fixed_text(void)
{
	int			lvl = NewGUCNestLevel();

	if (DateStyle != USE_ISO_DATES)
		(void) set_config_option("datestyle", "ISO", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_SAVE, true, 0, false);
	if (IntervalStyle != INTSTYLE_POSTGRES)
		(void) set_config_option("intervalstyle", "postgres", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_SAVE, true, 0, false);
	if (extra_float_digits < 3)
		(void) set_config_option("extra_float_digits", "3", PGC_USERSET, PGC_S_SESSION, GUC_ACTION_SAVE, true, 0, false);
	return lvl;
}

static char *
to_text(Oid type, Datum v)
{
	TypeIO	   *t = type_io(type);
	Oid			f;
	bool		vl;

	if (t)
		return OutputFunctionCall(&t->out, v);
	getTypeOutputInfo(type, &f, &vl);
	return OidOutputFunctionCall(f, v);
}

static char *
outtext(Oid type, Datum v)
{
	int			lvl = fixed_text();
	char	   *s = to_text(type, v);

	AtEOXact_GUC(true, lvl);
	return s;
}

static void
srow(StringInfo b, Relation r, TupleTableSlot *slot)
{
	TupleDesc	d = RelationGetDescr(r);
	int			lvl = fixed_text();

	slot_getallattrs(slot);
	for (int i = 0; i < d->natts; i++)
	{
		char	   *s = slot->tts_isnull[i] || TupleDescAttr(d, i)->attisdropped ? NULL : to_text(TupleDescAttr(d, i)->atttypid, slot->tts_values[i]);

		sstr(b, s);
		if (s)
			pfree(s);
	}
	AtEOXact_GUC(true, lvl);
}

/*
 * While ALTER TABLE rewrites a table, the catalog has the new columns but the
 * scan of the old rows still wants the old ones: these, for the table they
 * belong to.
 */
static bool altering;
static Oid	old_rel;
static TupleDesc old_desc;

/* read a row of values from "in" as a tuple */
static HeapTuple
gvals(Relation r)
{
	TupleDesc	d = old_desc && old_rel == r->rd_id ? old_desc : RelationGetDescr(r);
	Datum	   *v = palloc0(sizeof(Datum) * d->natts);
	bool	   *nu = palloc0(d->natts);
	HeapTuple	t;

	for (int i = 0; i < d->natts; i++)
		nu[i] = true;
	for (int i = 0; i < RelationGetNumberOfAttributes(r); i++)
	{
		Form_pg_attribute a = i < d->natts ? TupleDescAttr(d, i) : NULL;
		char	   *s = gstr();
		TypeIO	   *io;
		Oid			f,
					p;

		if (i >= d->natts || !s || a->attisdropped)
			continue;
		nu[i] = false;
		if ((io = type_io(a->atttypid)) != NULL)
			v[i] = InputFunctionCall(&io->in, s, io->param, a->atttypmod);
		else
		{
			getTypeInputInfo(a->atttypid, &f, &p);
			v[i] = OidInputFunctionCall(f, s, p, a->atttypmod);
		}
	}
	t = heap_form_tuple(d, v, nu);
	t->t_tableOid = r->rd_id;
	return t;
}

/* a row of the Source: its address there, its identity, its values */
typedef struct
{
	HeapTuple	t;
	uint64		hash;
	TransactionId dirty;		/* a running transaction that changed it */
	char	   *key;			/* its identity, in Go's own form */
	int			klen;
	int			strength;		/* the lock Go wants for a change that keeps the unique keys, or ASK */
	bool		part;			/* only some columns came, see Wish.part */
}			SrcRow;

#define ASK 0xff				/* leave the lock to Go */

static uint64
keyhash(const char *k, int n)
{
	return DatumGetUInt64(hash_any_extended((const unsigned char *) k, n, 0));
}

/*
 * Where a key stands in the index of the list of changed rows. A whole number
 * stands for itself, so rows that are changed in the order of their keys are
 * entered next to each other. Different keys may share a place.
 */
static int64
list_place(const char *k, int n)
{
	int64		v = 0;
	uint32		len;

	/* Go sends a key as 'k', then the length and the text of each column */
	if (n < 6 || n > 5 + 18 || k[0] != 'k')
		return (int64) keyhash(k, n);
	memcpy(&len, k + 1, 4);
	if (pg_ntoh32(len) != n - 5)	/* there is more than one column */
		return (int64) keyhash(k, n);
	for (int i = 5; i < n; i++)
	{
		if (k[i] < '0' || k[i] > '9')
			return (int64) keyhash(k, n);
		v = v * 10 + (k[i] - '0');
	}
	return v;
}

/* a Source row counts for everybody */
static void
src_header(HeapTuple t)
{
	t->t_data->t_ctid = t->t_self;
	HeapTupleHeaderSetXmin(t->t_data, FrozenTransactionId);
	HeapTupleHeaderSetXmax(t->t_data, InvalidTransactionId);
	t->t_data->t_infomask |= HEAP_XMAX_INVALID;
	HeapTupleHeaderSetCmin(t->t_data, 0);
}

static void
gsrc(Relation r, SrcRow *s)
{
	ItemPointerData tid;
	int			n;
	char	   *k;

	gtid(&tid);
	k = gbytes(&n);
	s->key = k;
	s->klen = n;
	s->part = false;
	s->strength = pq_getmsgbyte(&in);
	s->hash = keyhash(k, n);
	s->dirty = InvalidTransactionId;
	for (int i = 0; i < cur.ndirty; i++)
		if (cur.dirtyh[i] == s->hash)
			s->dirty = cur.dirtyx[i];
	s->t = gvals(r);
	ItemPointerSetBlockNumber(&tid, ItemPointerGetBlockNumberNoCheck(&tid) | SRC_BIT);
	s->t->t_self = tid;
	src_header(s->t);
}

/*
 * The Source rows the running statement was given last. An UPDATE or DELETE
 * comes back to them, and then needs no message to read them. When GIVEN rows
 * have come, the GIVEN before them are dropped.
 */
#define GIVEN 2048
typedef struct
{
	Oid			rel;
	ItemPointerData tid;
}			GivenKey;
typedef struct
{
	GivenKey	key;
	SrcRow		row;
}			GivenRow;
static struct
{
	TimestampTz stmt;			/* what Go tells statements apart by */
	LocalTransactionId xact;
	int			now;			/* the half being filled */
	MemoryContext cxt[2];
	HTAB	   *rows[2];
}			given;

static bool
given_current(void)
{
	return given.stmt == GetCurrentStatementStartTimestamp() && given.xact == MyProc->vxid.lxid;
}

static void
given_empty(int half)
{
	if (given.cxt[half])
		MemoryContextReset(given.cxt[half]);
	given.rows[half] = NULL;
}

static void
given_key(GivenKey *k, Oid rel, ItemPointer tid)
{
	memset(k, 0, sizeof(*k));
	k->rel = rel;
	k->tid = *tid;
}

static void
remember(Relation r, SrcRow *s)
{
	MemoryContext o;
	GivenKey	k;
	GivenRow   *g;
	bool		found;

	if (!given_current())
	{
		given_empty(0);
		given_empty(1);
		given.stmt = GetCurrentStatementStartTimestamp();
		given.xact = MyProc->vxid.lxid;
	}
	if (given.rows[given.now] && hash_get_num_entries(given.rows[given.now]) >= GIVEN)
	{
		given.now = !given.now;
		given_empty(given.now);
	}
	if (!given.cxt[given.now])
		given.cxt[given.now] = AllocSetContextCreate(TopMemoryContext, "vdb given rows", ALLOCSET_DEFAULT_SIZES);
	if (!given.rows[given.now])
	{
		HASHCTL		c = {.keysize = sizeof(GivenKey),.entrysize = sizeof(GivenRow),.hcxt = given.cxt[given.now]};

		given.rows[given.now] = hash_create("vdb given rows", 64, &c, HASH_ELEM | HASH_BLOBS | HASH_CONTEXT);
	}
	given_key(&k, r->rd_id, &s->t->t_self);
	g = hash_search(given.rows[given.now], &k, HASH_ENTER, &found);
	if (found && (s->part || !g->row.part))
		return;
	o = MemoryContextSwitchTo(given.cxt[given.now]);
	g->row = *s;
	g->row.t = heap_copytuple(s->t);
	g->row.key = palloc(s->klen);
	memcpy(g->row.key, s->key, s->klen);
	MemoryContextSwitchTo(o);
}

static SrcRow *
remembered(Relation r, ItemPointer tid)
{
	GivenKey	k;

	if (!given_current())
		return NULL;
	given_key(&k, r->rd_id, tid);
	for (int i = 0; i < 2; i++)
	{
		HTAB	   *h = given.rows[i ? !given.now : given.now];
		GivenRow   *g = h ? hash_search(h, &k, HASH_FIND, NULL) : NULL;

		if (g)
			return &g->row;
	}
	return NULL;
}

static void
store_src(HeapTuple t, TupleTableSlot *slot)
{
	ExecForceStoreHeapTuple(t, slot, false);
	ExecMaterializeSlot(slot);
	slot->tts_tableOid = t->t_tableOid; /* partitioned tables tell rows apart by it */
}

/* ---- SERIALIZABLE: PostgreSQL tracks reads and writes of a Source row under a tag made from its identity ---- */
static void
ssi_tag(uint64 h, ItemPointer t)
{
	ItemPointerSet(t, (BlockNumber) (h >> 32) | SRC_BIT, (OffsetNumber) ((h & 0x7fff) + 1));
}

static void
ssi_read(Relation r, uint64 h, Snapshot s)
{
	ItemPointerData t;

	ssi_tag(h, &t);
	PredicateLockTID(r, &t, s, InvalidTransactionId);
}

static void
ssi_write(Relation r, uint64 h)
{
	ItemPointerData t;

	ssi_tag(h, &t);
	CheckForSerializableConflictIn(r, &t, ItemPointerGetBlockNumber(&t));
}

/* ---- the touched list ---- */
typedef struct
{
	Relation	t,
				i;
	IndexScanDesc s;
	TupleTableSlot *slot;
	const char *key;
	int			len;
}			TList;

static void
tl_open(TList *l, Relation r, LOCKMODE m)
{
	l->t = table_open(touched_oid(r->rd_id, 't'), m);
	l->i = index_open(touched_oid(r->rd_id, 'i'), m);
	l->t->rd_tableam = heap;
	l->slot = table_slot_create(l->t, NULL);
	l->s = index_beginscan(l->t, l->i, SnapshotAny, NULL, 1, 0);
}

static void
tl_close(TList *l)
{
	index_endscan(l->s);
	ExecDropSingleTupleTableSlot(l->slot);
	index_close(l->i, NoLock);
	table_close(l->t, NoLock);
}

static void
tl_find(TList *l, const char *k, int n)
{
	ScanKeyData sk;

	l->key = k;
	l->len = n;
	ScanKeyInit(&sk, 1, BTEqualStrategyNumber, F_INT8EQ, Int64GetDatum(list_place(k, n)));
	index_rescan(l->s, &sk, 1, NULL, 0);
}

/* the next entry of the key, in any state of visibility, but not one known to be rolled back */
static HeapTuple
tl_next(TList *l, Buffer *buf)
{
	while (index_getnext_slot(l->s, ForwardScanDirection, l->slot))
	{
		bool		nul;
		bytea	   *k;

		l->s->xs_heap_continue = false; /* entries are never updated, so there is no chain to follow */
		if (HeapTupleHeaderXminInvalid(((HeapTupleTableSlot *) l->slot)->tuple->t_data))
		{
			l->s->kill_prior_tuple = true;	/* so that later lookups pass it by */
			continue;
		}
		k = DatumGetByteaPP(slot_getattr(l->slot, 2, &nul));
		if (VARSIZE_ANY_EXHDR(k) != l->len || memcmp(VARDATA_ANY(k), l->key, l->len) != 0)
			continue;
		*buf = ((BufferHeapTupleTableSlot *) l->slot)->buffer;
		return ((HeapTupleTableSlot *) l->slot)->tuple;
	}
	return NULL;
}

typedef enum { T_NONE, T_SELF, T_RUNNING, T_COMMITTED } TState;

static TState
tl_state(HeapTuple t)
{
	TransactionId x = HeapTupleHeaderGetXmin(t->t_data);

	if (TransactionIdIsCurrentTransactionId(x))
		return T_SELF;
	if (TransactionIdIsInProgress(x))
		return T_RUNNING;
	return x == FrozenTransactionId || TransactionIdDidCommit(x) ? T_COMMITTED : T_NONE;
}

/*
 * Is the Source row hidden from snapshot s? Under SERIALIZABLE the look also
 * reports a concurrent writer whose entry s cannot see. *dirty gets a running
 * transaction that touched the row, for the "dirty" snapshots of unique checks.
 */
static bool
tl_hidden(TList *l, Relation r, const char *k, int n, Snapshot s, TransactionId *dirty)
{
	HeapTuple	t;
	Buffer		buf;
	bool		hidden = false;

	tl_find(l, k, n);
	while ((t = tl_next(l, &buf)) != NULL)
	{
		if (s->snapshot_type == SNAPSHOT_MVCC)
		{
			bool		vis;

			LockBuffer(buf, BUFFER_LOCK_SHARE);
			vis = HeapTupleSatisfiesVisibility(t, s, buf);
			HeapCheckForSerializableConflictOut(vis, l->t, t, buf, s);
			LockBuffer(buf, BUFFER_LOCK_UNLOCK);
			hidden |= vis;
		}
		else
		{
			TState		st = tl_state(t);

			if (st == T_RUNNING && dirty)
				*dirty = HeapTupleHeaderGetXmin(t->t_data);
			hidden |= st == T_SELF || st == T_COMMITTED;
		}
	}
	return hidden;
}

/*
 * A scan asks about every Source row it reads, and most are not in the list. So
 * once a snapshot has asked often enough, the list is read through and the keys
 * it sees are kept in a Bloom filter: a key the filter lacks is not hidden. Any
 * other key is looked up as before. Entries other transactions add later are
 * invisible to the snapshot, and so are those of the running command.
 * After one of an earlier command that still runs, it is made again.
 */
static struct
{
	Oid			list;
	RelFileNumber file;
	SnapshotData s;				/* what tells it from others */
	TransactionId *xids;
	int64		asked;			/* keys looked up without a filter */
	bloom_filter *keys;
	MemoryContext cxt;
}			sieve;

#define LIST_ROWS 140			/* entries on a page of the list, about */
#define LOOKUP_COST 10			/* entries read through in the time of one lookup */

static void
sieve_drop(void)
{
	if (sieve.cxt)
		MemoryContextReset(sieve.cxt);
	sieve.list = InvalidOid;
	sieve.keys = NULL;
	sieve.xids = NULL;
	sieve.asked = 0;
}

static bool
sieve_fits(Relation t, Snapshot s)
{
	return sieve.list == t->rd_id && sieve.file == t->rd_locator.relNumber &&
		sieve.s.xmin == s->xmin && sieve.s.xmax == s->xmax && sieve.s.curcid == s->curcid &&
		sieve.s.xcnt == s->xcnt && sieve.s.subxcnt == s->subxcnt && sieve.s.suboverflowed == s->suboverflowed &&
		memcmp(sieve.xids, s->xip, sizeof(TransactionId) * s->xcnt) == 0 &&
		(s->subxcnt <= 0 || memcmp(sieve.xids + s->xcnt, s->subxip, sizeof(TransactionId) * s->subxcnt) == 0);
}

/* the filter for a snapshot that asks about n more keys, or NULL if looking them up is cheaper */
static bloom_filter *
sieve_for(TList *l, Snapshot s, int n)
{
	int64		rows;
	TupleTableSlot *slot;
	TableScanDesc scan;
	MemoryContext o;
	bloom_filter *f;

	if (s->snapshot_type != SNAPSHOT_MVCC || IsolationIsSerializable())
		return NULL;
	if (!sieve_fits(l->t, s))
	{
		sieve_drop();
		if (!sieve.cxt)
			sieve.cxt = AllocSetContextCreate(TopMemoryContext, "vdb list filter", ALLOCSET_DEFAULT_SIZES);
		sieve.xids = MemoryContextAlloc(sieve.cxt, sizeof(TransactionId) * (s->xcnt + Max(s->subxcnt, 0) + 1));
		if (s->xcnt > 0)
			memcpy(sieve.xids, s->xip, sizeof(TransactionId) * s->xcnt);
		if (s->subxcnt > 0)
			memcpy(sieve.xids + s->xcnt, s->subxip, sizeof(TransactionId) * s->subxcnt);
		sieve.s = *s;
		sieve.list = l->t->rd_id;
		sieve.file = l->t->rd_locator.relNumber;
	}
	if (sieve.keys)
		return sieve.keys;
	sieve.asked += n;
	rows = (int64) RelationGetNumberOfBlocks(l->t) * LIST_ROWS;
	if (sieve.asked * LOOKUP_COST < rows || n < 50)
		return NULL;
	o = MemoryContextSwitchTo(sieve.cxt);
	f = bloom_create(rows, work_mem, 0);
	MemoryContextSwitchTo(o);
	slot = table_slot_create(l->t, NULL);
	scan = table_beginscan(l->t, s, 0, NULL);
	while (table_scan_getnextslot(scan, ForwardScanDirection, slot))
	{
		bool		nul;
		int64		h = DatumGetInt64(slot_getattr(slot, 1, &nul));

		bloom_add_element(f, (unsigned char *) &h, sizeof(h));
	}
	table_endscan(scan);
	ExecDropSingleTupleTableSlot(slot);
	return sieve.keys = f;
}

/*
 * Before a row of the Source is changed, its newest entry in the list is looked
 * up, whoever made it. In a statement that changes many rows there is almost
 * never one, so the keys in the list are kept in a Bloom filter for that too.
 * Whether somebody else has added to the list since is told by a counter in
 * shared memory. An entry is counted once it is stored and before the lock on
 * its row's identity is released. Whoever holds that lock, and finds the count
 * unchanged, therefore knows every entry of the row.
 */
#define NCOUNTS 4096			/* tables that share a counter only cost each other a lookup */

static struct
{
	Oid			list;
	uint64		count;			/* the filter has every entry up to this one */
	int64		asked;			/* keys looked up without a filter */
	bloom_filter *keys;
	MemoryContext cxt;
}			entries;

static void
counts_init(void *p)
{
	for (int i = 0; i < NCOUNTS; i++)
		pg_atomic_init_u64((pg_atomic_uint64 *) p + i, 0);
}

static pg_atomic_uint64 *
list_count(Oid list)
{
	static pg_atomic_uint64 *counts;

	if (!counts)
	{
		bool		found;

		counts = GetNamedDSMSegment("vdb list counts", sizeof(*counts) * NCOUNTS, counts_init, &found);
	}
	return &counts[murmurhash32(list) % NCOUNTS];
}

static void
entries_drop(void)
{
	if (entries.cxt)
		MemoryContextReset(entries.cxt);
	entries.list = InvalidOid;
	entries.keys = NULL;
	entries.asked = 0;
}

/* an entry was stored: tell the others, and note it if the filter was complete until now */
static void
entries_add(Relation t, int64 place)
{
	uint64		n = pg_atomic_fetch_add_u64(list_count(t->rd_id), 1);

	if (entries.list != t->rd_id || !entries.keys)
		return;
	if (entries.count == n)
	{
		entries.count = n + 1;
		bloom_add_element(entries.keys, (unsigned char *) &place, sizeof(place));
	}
	else
		entries_drop();
}

/* is it certain that the list has no entry of this key? Its identity is locked */
static bool
entries_lack(Relation r, const char *k, int n)
{
	Oid			list = touched_oid(r->rd_id, 't');
	int64		place = list_place(k, n);

	if (entries.list != list)
	{
		entries_drop();
		entries.list = list;
	}
	if (entries.keys && entries.count != pg_atomic_read_u64(list_count(list)))
	{
		entries_drop();
		entries.list = list;
	}
	if (!entries.keys)
	{
		Relation	t;
		int64		rows;

		if (++entries.asked < 100)
			return false;
		t = table_open(list, AccessShareLock);
		rows = (int64) RelationGetNumberOfBlocks(t) * LIST_ROWS;
		if (entries.asked * LOOKUP_COST >= rows)
		{
			TupleTableSlot *slot;
			TableScanDesc scan;
			MemoryContext o;
			TransactionId last = InvalidTransactionId;
			bool		undone = false;

			if (!entries.cxt)
				entries.cxt = AllocSetContextCreate(TopMemoryContext, "vdb list entries", ALLOCSET_DEFAULT_SIZES);
			o = MemoryContextSwitchTo(entries.cxt);
			entries.keys = bloom_create(Max(rows * 2, 1000000), work_mem, 0);
			MemoryContextSwitchTo(o);
			entries.count = pg_atomic_read_u64(list_count(list));
			pg_memory_barrier();
			t->rd_tableam = heap;
			slot = table_slot_create(t, NULL);
			scan = table_beginscan(t, SnapshotAny, 0, NULL);
			while (table_scan_getnextslot(scan, ForwardScanDirection, slot))
			{
				HeapTuple	e = ((HeapTupleTableSlot *) slot)->tuple;
				TransactionId x = HeapTupleHeaderGetXmin(e->t_data);
				bool		nul;
				int64		h;

				if (x != last)
				{
					last = x;
					undone = tl_state(e) == T_NONE;
				}
				if (undone)
					continue;	/* rolled back, for good */
				h = DatumGetInt64(slot_getattr(slot, 1, &nul));
				bloom_add_element(entries.keys, (unsigned char *) &h, sizeof(h));
			}
			table_endscan(scan);
			ExecDropSingleTupleTableSlot(slot);
		}
		table_close(t, NoLock);
		if (!entries.keys)
			return false;
	}
	return bloom_lacks_element(entries.keys, (unsigned char *) &place, sizeof(place));
}

/* like PostgreSQL's own TRUNCATE, seen by every snapshot once committed */
static bool
tl_truncated(TList *l)
{
	HeapTuple	t;
	Buffer		buf;

	tl_find(l, WHOLE_TABLE, strlen(WHOLE_TABLE));
	while ((t = tl_next(l, &buf)) != NULL)
		if (tl_state(t) == T_SELF || tl_state(t) == T_COMMITTED)
			return true;
	return false;
}

/* has a DELETE of every row, or a TRUNCATE, hidden the whole Source table from s? */
static bool
tl_emptied(TList *l, Relation r, Snapshot s, TransactionId *dirty)
{
	return tl_truncated(l) || tl_hidden(l, r, EVERY_ROW, strlen(EVERY_ROW), s, dirty);
}

/*
 * Has a change of a Source row been made that s cannot see, and that was not
 * rolled back? Then a DELETE of every row has to look at each of them.
 */
static bool
tl_unseen(Relation r, Snapshot s)
{
	Relation	t = table_open(touched_oid(r->rd_id, 't'), AccessShareLock);
	TupleTableSlot *slot;
	TableScanDesc scan;
	bool		found = false;

	t->rd_tableam = heap;
	slot = table_slot_create(t, NULL);
	scan = table_beginscan(t, SnapshotAny, 0, NULL);
	while (!found && table_scan_getnextslot(scan, ForwardScanDirection, slot))
	{
		HeapTuple	h = ((HeapTupleTableSlot *) slot)->tuple;
		Buffer		buf = ((BufferHeapTupleTableSlot *) slot)->buffer;

		if (tl_state(h) == T_NONE)
			continue;
		LockBuffer(buf, BUFFER_LOCK_SHARE);
		found = !HeapTupleSatisfiesVisibility(h, s, buf);
		LockBuffer(buf, BUFFER_LOCK_UNLOCK);
	}
	table_endscan(scan);
	ExecDropSingleTupleTableSlot(slot);
	table_close(t, NoLock);
	return found;
}

static void
tl_add(Relation r, const char *k, int n, ItemPointer now, int strength)
{
	TList		l;
	Datum		v[4];
	bool		nu[4] = {false, false, false, false};
	bytea	   *b = palloc(n + VARHDRSZ);
	TupleTableSlot *slot;

	if (cur.cid < sieve.s.curcid)
		sieve.list = InvalidOid;	/* its snapshot would see this one */
	SET_VARSIZE(b, n + VARHDRSZ);
	memcpy(VARDATA(b), k, n);
	l.t = table_open(touched_oid(r->rd_id, 't'), RowExclusiveLock);
	l.i = index_open(touched_oid(r->rd_id, 'i'), RowExclusiveLock);
	l.t->rd_tableam = heap;
	v[0] = Int64GetDatum(list_place(k, n));
	v[1] = PointerGetDatum(b);
	v[2] = PointerGetDatum(now);
	v[3] = Int16GetDatum(strength);
	slot = MakeSingleTupleTableSlot(RelationGetDescr(l.t), &TTSOpsHeapTuple);
	ExecStoreHeapTuple(heap_form_tuple(RelationGetDescr(l.t), v, nu), slot, false);
	heap->tuple_insert(l.t, slot, cur.cid, 0, NULL);
	nbt.aminsert(l.i, v, nu, &slot->tts_tid, l.t, UNIQUE_CHECK_NO, false, NULL);
	entries_add(l.t, DatumGetInt64(v[0]));
	ExecDropSingleTupleTableSlot(slot);
	index_close(l.i, NoLock);
	table_close(l.t, NoLock);
}

/*
 * The stored version may have been changed again since the entry was made:
 * follow it to the first change of the key, or the end. A running one is what
 * a claim has to wait for.
 */
static void
chain(Relation r, ItemPointer tid, TState *st, TransactionId *owner, int *strength)
{
	ItemPointerData at = *tid;

	while (*strength < 3)
	{
		HeapTupleData t;
		Buffer		buf;
		TransactionId x;
		bool		last,
					key;

		t.t_self = at;
		if (!heap_fetch(r, SnapshotAny, &t, &buf, false))
			break;
		LockBuffer(buf, BUFFER_LOCK_SHARE);
		if ((t.t_data->t_infomask & HEAP_XMAX_INVALID) || HEAP_XMAX_IS_LOCKED_ONLY(t.t_data->t_infomask))
		{
			UnlockReleaseBuffer(buf);
			break;
		}
		x = HeapTupleHeaderGetUpdateXid(t.t_data);
		at = t.t_data->t_ctid;
		last = ItemPointerEquals(&at, &t.t_self) || ItemPointerIndicatesMovedPartitions(&at);
		key = last || (t.t_data->t_infomask2 & HEAP_KEYS_UPDATED) != 0;
		UnlockReleaseBuffer(buf);
		if (TransactionIdIsCurrentTransactionId(x))
			break;
		if (TransactionIdIsInProgress(x))
		{
			if (key)
				*strength = 3;
			if (key || *st != T_RUNNING)
				*st = T_RUNNING, *owner = x;
		}
		else if (!TransactionIdDidCommit(x))
			break;
		else if (key)
			*strength = 3;
		if (last)
			break;
	}
}

/* ---- locks on the identity of a Source row, in PostgreSQL's lock manager ---- */
static void
id_tag(LOCKTAG *t, const char *k, int n)
{
	uint64		h = keyhash(k, n);

	SET_LOCKTAG_ADVISORY(*t, MyDatabaseId, cur.rel->rd_id ^ (uint32) (h >> 32), (uint32) h, 7);
}

static void
all_tag(LOCKTAG *t)
{
	SET_LOCKTAG_ADVISORY(*t, MyDatabaseId, cur.rel->rd_id, 0, 8);
}

static const LOCKMODE id_mode[] = {AccessShareLock, RowShareLock, ExclusiveLock, AccessExclusiveLock};
#define intent(s) ((s) < 2 ? RowShareLock : RowExclusiveLock)
#define every(s) ((s) < 2 ? ShareLock : ExclusiveLock)

static bool
try_lock(LOCKTAG *t, LOCKMODE m)
{
	return LockAcquire(t, m, false, true) != LOCKACQUIRE_NOT_AVAIL;
}

/*
 * Lock an identity the way heap_lock_tuple locks a row: whoever is compatible
 * with the holders gets it at once, even past a waiter; a waiter queues, unless
 * it holds the row already, and waits for the holders themselves. So nobody
 * ever waits on the identity lock itself. A lock taken inside a savepoint comes
 * with a second one that only says when the savepoint is rolled back.
 */
static void
sub_tag(LOCKTAG *t, LOCKTAG *one, int proc)
{
	SET_LOCKTAG_ADVISORY(*t, one->locktag_field1 ^ (uint32) proc << 8, one->locktag_field2, one->locktag_field3, 9);
}

static bool
id_lock(LOCKTAG *one, int s, bool nowait)
{
	LOCKTAG		queue = *one,
				sub;
	bool		queued = false;

	queue.locktag_field4 = 10;
	while (!try_lock(one, id_mode[s]))
	{
		VirtualTransactionId *v;
		bool		again = false;

		if (nowait)
			return false;
		if (!queued && !LockHeldByMe(one, AccessShareLock, true))
		{
			(void) LockAcquire(&queue, id_mode[s], false, false);
			queued = true;
			continue;
		}
		v = GetLockConflicts(one, id_mode[s], NULL);
		for (; VirtualTransactionIdIsValid(*v) && !again; v++)
		{
			sub_tag(&sub, one, v->procNumber);
			if (!try_lock(&sub, ShareLock))
			{
				(void) LockAcquire(&sub, ShareLock, false, false);
				again = true;
			}
			LockRelease(&sub, ShareLock, false);
			if (!again)
				again = VirtualXactLock(*v, true);
		}
	}
	if (queued)
		LockRelease(&queue, id_mode[s], false);
	if (GetCurrentTransactionNestLevel() > 1)
	{
		sub_tag(&sub, one, MyProcNumber);
		(void) LockAcquire(&sub, ExclusiveLock, false, false);
	}
	return true;
}

static const LockTupleMode tup_mode[] = {LockTupleKeyShare, LockTupleShare, LockTupleNoKeyExclusive, LockTupleExclusive};

/* take the row Go sends, unless it is the one PostgreSQL already has */
static void
take_row(void)
{
	if (pq_getmsgbyte(&in))
		return;
	ExecForceStoreHeapTuple(gvals(cur.rel), cur.slot, false);
	ExecMaterializeSlot(cur.slot);
}

/* lock an identity, and with it the table's lock for all of them */
static bool
lock_identity(const char *k, int klen, int s, bool nowait)
{
	LOCKTAG		all,
				one;

	all_tag(&all);
	id_tag(&one, k, klen);
	if (LockAcquire(&all, intent(s), false, nowait) == LOCKACQUIRE_NOT_AVAIL)
		return false;
	if (id_lock(&one, s, nowait))
		return true;
	LockRelease(&all, intent(s), false);
	return false;
}

/*
 * tl_truncated() for a statement that changes many rows, asked once per command:
 * its lock on the table keeps every other session's TRUNCATE out, and one of
 * this session is a command of its own.
 */
static bool
truncated_before(TList *l, Relation r)
{
	static Oid	rel;
	static LocalTransactionId xact;
	static CommandId cid;

	if (rel == r->rd_id && xact == MyProc->vxid.lxid && cid == GetCurrentCommandId(false))
		return false;
	rel = InvalidOid;
	if (tl_truncated(l))
		return true;
	rel = r->rd_id;
	xact = MyProc->vxid.lxid;
	cid = GetCurrentCommandId(false);
	return false;
}

/*
 * No DELETE of every row has been made, as far as this command has to know: it
 * keeps the table's lock for all identities, which such a DELETE needs for
 * itself, until the command is done.
 */
static struct
{
	Oid			rel;
	LocalTransactionId xact;
	SubTransactionId sub;
	CommandId	cid;
	ResourceOwner owner;
	LOCKTAG		all;
}			standing;

static bool
standing_holds(void)
{
	return OidIsValid(standing.rel) && standing.xact == MyProc->vxid.lxid && standing.sub == GetCurrentSubTransactionId();
}

static void
standing_ends(void)
{
	if (standing_holds())
	{
		ResourceOwner was = CurrentResourceOwner;

		CurrentResourceOwner = standing.owner;
		LockRelease(&standing.all, RowExclusiveLock, false);
		CurrentResourceOwner = was;
	}
	standing.rel = InvalidOid;
}

/* the newest entry of a key that was not rolled back: its state, and l at it */
static TState
tl_newest(TList *l, const char *k, int n, HeapTuple *t)
{
	Buffer		buf;

	tl_find(l, k, n);
	while ((*t = tl_next(l, &buf)) != NULL)
	{
		TState		st = tl_state(*t);

		if (st != T_NONE)
			return st;
	}
	return T_NONE;
}

/* have all Source rows been deleted for good, or by this transaction? */
static bool
all_gone(Relation r)
{
	TList		l;
	HeapTuple	t;
	TState		st;
	bool		gone;

	tl_open(&l, r, AccessShareLock);
	st = tl_newest(&l, EVERY_ROW, strlen(EVERY_ROW), &t);
	gone = st == T_COMMITTED || st == T_SELF || tl_truncated(&l);
	tl_close(&l);
	return gone;
}

/*
 * Tell Go the newest change of a Source row. changing: a running
 * statement holds a lock on the row to change it, and is likely to ask for more.
 */
static TState
s_touch(StringInfo out, const char *k, int klen, bool follow, bool changing)
{
	Relation	r = cur.rel;
	TList		l;
	HeapTuple	t;
	TState		st;
	ItemPointerData now;
	TransactionId x = InvalidTransactionId;
	CommandId	cid = 0;
	int			strength = 3;

	ItemPointerSetInvalid(&now);
	tl_open(&l, r, AccessShareLock);
	if (truncated_before(&l, r))
		st = T_COMMITTED;
	else
	{
		st = tl_newest(&l, k, klen, &t);
		if (st == T_NONE && !(changing && standing.rel == r->rd_id && standing_holds() && standing.cid == GetCurrentCommandId(false)))
		{
			st = tl_newest(&l, EVERY_ROW, strlen(EVERY_ROW), &t);
			if (st == T_NONE && changing)
			{
				standing_ends();
				standing.rel = r->rd_id;
				standing.xact = MyProc->vxid.lxid;
				standing.sub = GetCurrentSubTransactionId();
				standing.cid = GetCurrentCommandId(false);
				standing.owner = CurrentResourceOwner;
				all_tag(&standing.all);
				(void) LockAcquire(&standing.all, RowExclusiveLock, false, false);
			}
		}
		if (st != T_NONE)
		{
			bool		nul;

			now = *(ItemPointer) DatumGetPointer(slot_getattr(l.slot, 3, &nul));
			strength = DatumGetInt16(slot_getattr(l.slot, 4, &nul));
			x = HeapTupleHeaderGetXmin(t->t_data);
			if (st == T_SELF)
				cid = HeapTupleHeaderGetCmin(t->t_data);
		}
	}
	tl_close(&l);
	if (follow && (st == T_RUNNING || st == T_COMMITTED) &&
		ItemPointerIsValid(&now) && !ItemPointerIndicatesMovedPartitions(&now))
		chain(r, &now, &st, &x, &strength);
	pq_sendbyte(out, st);
	pq_sendbyte(out, strength);
	pq_sendint32(out, x);
	stid(out, &now);
	pq_sendint32(out, cid);
	return st;
}

static void
unlock_identity(const char *k, int klen, int s)
{
	LOCKTAG		all,
				one;

	all_tag(&all);
	id_tag(&one, k, klen);
	if (GetCurrentTransactionNestLevel() > 1)
	{
		LOCKTAG		sub;

		sub_tag(&sub, &one, MyProcNumber);
		LockRelease(&sub, ExclusiveLock, false);
	}
	LockRelease(&one, id_mode[s], false);
	LockRelease(&all, intent(s), false);
}

/* PostgreSQL's own lock on a stored row; cur.res says why not */
static bool
lock_stored(ItemPointer tid, int s, LockWaitPolicy p)
{
	HeapTupleData t;
	Buffer		buf;

	t.t_self = *tid;
	cur.res = heap_lock_tuple(cur.rel, &t, cur.cid, tup_mode[s], p, false, &buf, cur.f);
	if (cur.res == TM_Ok && cur.crosscheck)
	{
		/* heap_update's own test for foreign-key actions, made before the pipeline runs */
		LockBuffer(buf, BUFFER_LOCK_SHARE);
		if (!HeapTupleSatisfiesVisibility(&t, cur.crosscheck, buf))
		{
			cur.res = TM_Updated;
			cur.f->ctid = t.t_data->t_ctid;
			cur.f->xmax = HeapTupleHeaderGetUpdateXid(t.t_data);
			cur.f->cmax = InvalidCommandId;
		}
		LockBuffer(buf, BUFFER_LOCK_UNLOCK);
	}
	ReleaseBuffer(buf);
	return cur.res == TM_Ok;
}

/* store a new version of a row that is locked, or remove it */
/* where the last changed Source row was stored; a row there of another table only loses a hint */
static ItemPointerData first_version;

static void
store_change(bool update, bool src, ItemPointer tid, const char *k, int klen, int strength)
{
	Relation	r = cur.rel;
	ItemPointerData now;

	cur.res = TM_Ok;
	if (src)
	{
		ssi_write(r, keyhash(k, klen));
		if (update)
		{
			heap->tuple_insert(r, cur.slot, cur.cid, 0, NULL);
			now = first_version = cur.slot->tts_tid;
			*cur.lm = tup_mode[strength];
			*cur.ui = TU_All;
		}
		else if (cur.moved)
			ItemPointerSetMovedPartitions(&now);
		else
			ItemPointerSetInvalid(&now);
		tl_add(r, k, klen, &now, strength);
	}
	else if (update)
		cur.res = heap->tuple_update(r, tid, cur.slot, cur.cid, cur.snap, cur.crosscheck, true, cur.f, cur.lm, cur.ui);
	else
		cur.res = heap->tuple_delete(r, tid, cur.cid, cur.snap, cur.crosscheck, true, cur.f, cur.moved);
	if (cur.res != TM_Ok)
		elog(ERROR, "a locked row was changed by somebody else (%d)", cur.res);
}

/*
 * A Source row whose identity one of VDB's own rows holds does not count: the
 * Source took a key VDB had already used, and VDB's row stands for it. Nothing
 * is written for that; it is looked up in the table's unique index on the
 * identity columns, so it ends when VDB's row goes. Unique checks against the
 * Source do not ask this: a row being inserted holds its key already.
 */
typedef struct
{
	int			n;				/* identity columns; 0: nothing to look for */
	int			col[INDEX_MAX_KEYS];	/* their positions, in the key's order */
}			Identity;

static Identity
gidentity(void)
{
	Identity	id = {0};
	int			n = pq_getmsgint(&in, 4);

	for (int i = 0; i < n; i++)
	{
		int			c = pq_getmsgint(&in, 4);

		if (i < INDEX_MAX_KEYS)
			id.col[i] = c;
	}
	id.n = n <= INDEX_MAX_KEYS ? n : 0;
	return id;
}

/* the btree that is unique on exactly the identity columns, or NULL */
static Relation
identity_index(Relation r, const Identity *id)
{
	List	   *all = RelationGetIndexList(r);
	Relation	found = NULL;
	ListCell   *c;

	foreach(c, all)
	{
		Relation	i = index_open(lfirst_oid(c), AccessShareLock);
		Form_pg_index x = i->rd_index;
		int			same = 0;

		if (i->rd_rel->relam == BTREE_AM_OID && x->indisunique && x->indisvalid && x->indnkeyatts == id->n &&
			RelationGetIndexPredicate(i) == NIL)
			for (int k = 0; k < id->n; k++)
				for (int j = 0; j < id->n; j++)
					same += x->indkey.values[k] == id->col[j] + 1;
		if (same == id->n)
		{
			found = i;
			break;
		}
		index_close(i, AccessShareLock);
	}
	list_free(all);
	return found;
}

/*
 * Does a row of r that snapshot s sees hold the identity in key k? "holder",
 * if not NULL, gets that row.
 */
static bool
held(Relation r, Relation idx, const Identity *id, const char *k, int n, Snapshot s, TupleTableSlot *holder)
{
	Datum		v[INDEX_MAX_KEYS];
	ScanKeyData keys[INDEX_MAX_KEYS];
	const char *p = k + 1,
			   *end = k + n;
	IndexScanDesc scan;
	bool		found = false;

	if (n < 1 || k[0] != 'k')
		return false;			/* a whole row: there is no key to hold */
	for (int i = 0; i < id->n; i++)
	{
		Form_pg_attribute a = TupleDescAttr(RelationGetDescr(r), id->col[i]);
		uint32		len;
		char	   *text;
		TypeIO	   *io;
		Oid			f,
					param;

		if (end - p < 4)
			return false;
		memcpy(&len, p, 4);
		len = pg_ntoh32(len);
		p += 4;
		if (len > (uint32) (end - p))
			return false;
		text = pnstrdup(p, len);
		p += len;
		if ((io = type_io(a->atttypid)) != NULL)
			v[i] = InputFunctionCall(&io->in, text, io->param, a->atttypmod);
		else
		{
			getTypeInputInfo(a->atttypid, &f, &param);
			v[i] = OidInputFunctionCall(f, text, param, a->atttypmod);
		}
	}
	for (int i = 0; i < id->n; i++)
		for (int j = 0; j < id->n; j++)
			if (idx->rd_index->indkey.values[i] == id->col[j] + 1)
			{
				Oid			t = idx->rd_opcintype[i];
				Oid			eq = get_opfamily_member(idx->rd_opfamily[i], t, t, BTEqualStrategyNumber);

				ScanKeyEntryInitialize(&keys[i], 0, i + 1, BTEqualStrategyNumber, t,
									   idx->rd_indcollation[i], get_opcode(eq), v[j]);
			}
	/* nbtree itself: the table's own index methods bring the Source's rows in */
	scan = nbt.ambeginscan(idx, id->n, 0);
	scan->heapRelation = r;
	scan->xs_snapshot = s;
	scan->parallel_scan = NULL;
	nbt.amrescan(scan, keys, id->n, NULL, 0);
	while (!found && nbt.amgettuple(scan, ForwardScanDirection))
	{
		ItemPointerData tid = scan->xs_heaptid;
		Buffer		buf = ReadBuffer(r, ItemPointerGetBlockNumber(&tid));
		HeapTupleData t;
		bool		dead;

		LockBuffer(buf, BUFFER_LOCK_SHARE);
		found = heap_hot_search_buffer(&tid, r, buf, s, &t, &dead, true);
		if (found && holder)
			ExecForceStoreHeapTuple(heap_copytuple(&t), holder, true);
		UnlockReleaseBuffer(buf);
	}
	nbt.amendscan(scan);
	IndexScanEnd(scan);
	return found;
}

/*
 * The answer for one Source row: 0, it counts; 1, a change hides it; 2, only
 * VDB's row that holds its key does, and that row follows.
 */
static void
s_hidden(StringInfo out, Relation r, Relation idx, const Identity *id, const char *k, int n, bool changed, TupleTableSlot *holder)
{
	if (changed || !idx || !held(r, idx, id, k, n, cur.snap, holder))
		pq_sendbyte(out, changed);
	else
	{
		pq_sendbyte(out, 2);
		srow(out, r, holder);
	}
}

/* the keys VDB's own rows hold, as Go writes them, until there are more than most */
static uint32
held_keys(StringInfo out, Relation r, const Identity *id, Snapshot s, uint32 n, uint32 most)
{
	TupleTableSlot *slot = MakeSingleTupleTableSlot(RelationGetDescr(r), &TTSOpsBufferHeapTuple);
	TableScanDesc scan = heap->scan_begin(r, s, 0, NULL, NULL, SO_TYPE_SEQSCAN | SO_ALLOW_PAGEMODE);
	int			lvl = fixed_text();
	StringInfoData k;

	initStringInfo(&k);
	while (n <= most && heap->scan_getnextslot(scan, ForwardScanDirection, slot))
	{
		bool		null = false;

		resetStringInfo(&k);
		pq_sendbyte(&k, 'k');
		for (int i = 0; i < id->n && !null; i++)
		{
			Datum		v = slot_getattr(slot, id->col[i] + 1, &null);

			if (!null)
			{
				char	   *text = to_text(TupleDescAttr(RelationGetDescr(r), id->col[i])->atttypid, v);

				sstr(&k, text);
				pfree(text);
			}
		}
		if (null)
			continue;
		sbytes(out, k.data, k.len);
		n++;
	}
	AtEOXact_GUC(true, lvl);
	heap->scan_end(scan);
	ExecDropSingleTupleTableSlot(slot);
	return n;
}

/* one storage step Go asks for */
static void
step(StringInfo out)
{
	Relation	r = cur.rel;
	char		op = pq_getmsgbyte(&in);

	switch (op)
	{
		case 'h':				/* which of these Source rows are hidden? */
			{
				Identity	id = gidentity();
				int			n = pq_getmsgint(&in, 4);
				Relation	idx = NULL;
				TList		l;
				bool		all;
				TransactionId deleting = InvalidTransactionId;
				bloom_filter *f;
				TupleTableSlot *holder = MakeSingleTupleTableSlot(RelationGetDescr(r), &TTSOpsHeapTuple);

				tl_open(&l, r, AccessShareLock);
				all = tl_emptied(&l, r, cur.snap, &deleting);
				f = all ? NULL : sieve_for(&l, cur.snap, n);
				if (id.n > 0 && cur.snap->snapshot_type == SNAPSHOT_MVCC && RelationGetNumberOfBlocks(r) > 0)
					idx = identity_index(r, &id);
				for (int i = 0; i < n; i++)
				{
					int			len;
					char	   *k = gbytes(&len);
					TransactionId x = deleting;

					if (f)
					{
						int64		h = list_place(k, len);

						if (bloom_lacks_element(f, (unsigned char *) &h, sizeof(h)))
						{
							s_hidden(out, r, idx, &id, k, len, false, holder);
							pfree(k);
							continue;
						}
					}
					s_hidden(out, r, idx, &id, k, len, all || tl_hidden(&l, r, k, len, cur.snap, &x), holder);
					if (TransactionIdIsValid(x) && cur.snap->snapshot_type == SNAPSHOT_DIRTY && cur.ndirty < 64)
					{
						cur.dirtyh[cur.ndirty] = keyhash(k, len);
						cur.dirtyx[cur.ndirty++] = x;
					}
					pfree(k);
				}
				if (idx)
					index_close(idx, AccessShareLock);
				tl_close(&l);
				ExecDropSingleTupleTableSlot(holder);
				break;
			}
		case 'k':				/* every hidden key, unless there are too many */
			{
				Identity	id = gidentity();
				uint32		most = pq_getmsgint(&in, 4),
							n = 0;
				Relation	l = table_open(touched_oid(r->rd_id, 't'), AccessShareLock);
				TupleTableSlot *slot;
				TableScanDesc scan;
				int			at;
				bool		all = false;

				l->rd_tableam = heap;
				slot = table_slot_create(l, NULL);
				at = out->len;
				pq_sendbyte(out, 0);
				pq_sendint32(out, 0);
				if (RelationGetNumberOfBlocks(l) > 0)
				{
					TList		w;

					tl_open(&w, r, AccessShareLock);
					all = tl_emptied(&w, r, cur.snap, NULL);
					tl_close(&w);
				}
				scan = table_beginscan(l, cur.snap, 0, NULL);
				while (!all && n <= most && table_scan_getnextslot(scan, ForwardScanDirection, slot))
				{
					bool		nul;
					bytea	   *k = DatumGetByteaPP(slot_getattr(slot, 2, &nul));

					sbytes(out, VARDATA_ANY(k), VARSIZE_ANY_EXHDR(k));
					n++;
				}
				table_endscan(scan);
				ExecDropSingleTupleTableSlot(slot);
				table_close(l, NoLock);
				if (!all && id.n > 0 && RelationGetNumberOfBlocks(r) > 0)
					n = held_keys(out, r, &id, cur.snap, n, most);
				out->data[at] = all ? 1 : n > most ? 2 : 0;
				n = pg_hton32(n);
				memcpy(out->data + at + 1, &n, 4);
				break;
			}
		case 'i':				/* store a new row */
			take_row();
			if (cur.speculative)
				heap->tuple_insert_speculative(r, cur.slot, cur.cid, cur.options, cur.bi, cur.token);
			else
				heap->tuple_insert(r, cur.slot, cur.cid, cur.options, cur.bi);
			stid(out, &cur.slot->tts_tid);
			break;
		case 'u':				/* store a new version */
		case 'd':				/* remove a row */
			{
				bool		src = pq_getmsgbyte(&in);
				ItemPointerData tid;
				int			klen;
				char	   *k = gbytes(&klen);
				int			strength = pq_getmsgbyte(&in);

				gtid(&tid);
				if (op == 'u')
					take_row();
				store_change(op == 'u', src, &tid, k, klen, strength);
				break;
			}
		case 't':				/* hide every Source row: a TRUNCATE, or a DELETE */
			{
				ItemPointerData none;
				const char *what = pq_getmsgbyte(&in) ? EVERY_ROW : WHOLE_TABLE;

				ItemPointerSetInvalid(&none);
				if (what[1] == 'a')
					cur.cid = GetCurrentCommandId(true);
				tl_add(r, what, strlen(what), &none, 3);
				break;
			}
		case 'l':				/* lock an identity */
			{
				int			klen;
				char	   *k = gbytes(&klen);
				int			s = pq_getmsgbyte(&in);

				pq_sendbyte(out, lock_identity(k, klen, s, pq_getmsgbyte(&in) != 0));
				break;
			}
		case 'n':				/* unlock it */
			{
				int			klen;
				char	   *k = gbytes(&klen);

				unlock_identity(k, klen, pq_getmsgbyte(&in));
				break;
			}
		case 'a':				/* lock every identity, if that needs no wait */
			{
				LOCKTAG		all;

				all_tag(&all);
				pq_sendbyte(out, try_lock(&all, every(pq_getmsgbyte(&in))));
				break;
			}
		case 'f':				/* the newest change of a Source row */
			{
				int			klen;
				char	   *k = gbytes(&klen);

				s_touch(out, k, klen, pq_getmsgbyte(&in) != 0, false);
				break;
			}
		case 'g':				/* the same for many, of a table that a batch wrote to */
			{
				Relation	was = cur.rel;

				cur.rel = RelationIdGetRelation(pq_getmsgint(&in, 4));
				if (!cur.rel)
					elog(ERROR, "the table is gone");
				for (int n = pq_getmsgint(&in, 4); n > 0; n--)
				{
					int			klen;
					char	   *k = gbytes(&klen);

					s_touch(out, k, klen, true, false);
					pfree(k);
				}
				RelationClose(cur.rel);
				cur.rel = was;
				break;
			}
		case 'w':				/* wait for a transaction to end */
			XactLockTableWait(pq_getmsgint(&in, 4), NULL, NULL, XLTW_None);
			break;
		case 's':				/* PostgreSQL's own lock on a stored row */
			{
				ItemPointerData tid;
				int			s;

				gtid(&tid);
				s = pq_getmsgbyte(&in);
				pq_sendbyte(out, lock_stored(&tid, s, (LockWaitPolicy) pq_getmsgbyte(&in)));
				break;
			}
		default:
			elog(ERROR, "unknown storage step '%c'", op);
	}
}

/* the steps Go lists in its answer to a write */
static void
rest(void)
{
	StringInfoData none;

	initStringInfo(&none);
	for (int n = pq_getmsgint(&in, 4); n > 0; n--)
	{
		resetStringInfo(&none);
		step(&none);
	}
	pfree(none.data);
}

/* the last ones; any, because they wait in a sort or a hash table first; none; only which rows they were */
enum
{KEEP_RECENT, KEEP_ALL, KEEP_NONE, KEEP_PART};

/* the statement the executor is running */
static struct
{
	char		op;				/* I, U or D when its rows may go in batches */
	bool		back;			/* it may be read backwards (a cursor) */
	char		keep;			/* the rows of a scan it may come back to, see KEEP_RECENT */
	bool		on;				/* the executor is in its main part, not finishing up */
	Oid			emptied;		/* a table whose Source rows it has deleted in one step */
}			run;

/*
 * ---- reading the Source's rows in pages ----
 * A scan asks for the next page when it has used up the last. Go keeps its
 * place on the Source for as long as the client's statement runs, so a scan
 * that outlives it (a cursor) first gets the rest of its rows.
 */
typedef struct
{
	Relation	rel;
	Snapshot	snap;
	SrcRow	   *src;
	int			n,				/* rows in src */
				at;				/* the next one */
	int64		before;			/* rows in the pages before this one */
	uint32		id;				/* Go's number for the scan; 0: no more rows */
	bool		part;			/* see Wish.part */
	TimestampTz stmt;
	MemoryContext cxt;			/* the page's */
	bool		linked;
	dlist_node	node;
	MemoryContextCallback cb;
}			Pages;
static dlist_head reading = DLIST_STATIC_INIT(reading);
static uint32 *ended;			/* scans to be closed, told with the next one */
static int	nended,
			maxended;

static void
pages_unlink(void *arg)
{
	Pages	   *p = arg;

	if (p->linked)
		dlist_delete(&p->node);
	p->linked = false;
}

static void
pages_end(Pages *p)
{
	pages_unlink(p);
	if (p->id == 0)
		return;
	if (nended == maxended)
	{
		maxended = maxended ? maxended * 2 : 64;
		ended = ended ? repalloc(ended, sizeof(uint32) * maxended) : MemoryContextAlloc(TopMemoryContext, sizeof(uint32) * maxended);
	}
	ended[nended++] = p->id;
	p->id = 0;
}

/*
 * ---- what a scan needs of the Source ----
 * PostgreSQL does not tell table storage what a scan's rows are for. The plan
 * does: which columns are used, which conditions every row has to meet, and
 * whether the rows are only counted. A scan's requests to Go say so, and Go
 * decides what to make of it. PostgreSQL checks the conditions again.
 */
typedef struct Wish
{
	dlist_node	node;
	MemoryContextCallback cb;
	PlanState  *ps;
	ExecProcNodeMtd real;
	Oid			rel;
	bool		all;			/* every column */
	bool		values;			/* nobody asks which row a value came from */
	bool		part;			/* the rows are only read to be deleted: nobody asks for their other columns */
	Bitmapset  *cols;
	char	   *filter;
	Bitmapset  *fcols;			/* the filter's columns */
	bool		count;			/* only the number of rows matters */
}			Wish;
static dlist_head wishes = DLIST_STATIC_INIT(wishes);
static Wish *wish;				/* of the scan that is running */
static SrcRow *owed;			/* the row it reads now, to be remembered if the condition holds */
static bool asked_part;			/* of the scan that is being asked for */

static Wish *
wish_of(PlanState *ps)
{
	dlist_iter	i;

	dlist_foreach(i, &wishes)
		if (dlist_container(Wish, node, i.cur)->ps == ps)
			return dlist_container(Wish, node, i.cur);
	return NULL;
}

/* the wish that belongs to a scan of r with snapshot s, if it is the plan's own scan and not one of a trigger or a check */
static Wish *
wish_for(Relation r, Snapshot s)
{
	return wish && wish->rel == r->rd_id && wish->ps->state->es_snapshot == s ? wish : NULL;
}

static TupleTableSlot *
wish_next(PlanState *ps)
{
	Wish	   *was = wish,
			   *w = wish_of(ps);
	SrcRow	   *was_owed = owed;
	TupleTableSlot *s;

	wish = w;
	owed = NULL;
	PG_TRY();
	{
		s = w->real(ps);
		if (owed && !TupIsNull(s))
			remember(((ScanState *) ps)->ss_currentRelation, owed);
	}
	PG_FINALLY();
	{
		wish = was;
		owed = was_owed;
	}
	PG_END_TRY();
	return s;
}

static void
s_cols(StringInfo b, Bitmapset *cols)
{
	int			c = -1;

	pq_sendint32(b, bms_num_members(cols));
	while ((c = bms_next_member(cols, c)) >= 0)
		pq_sendint16(b, c - 1);
}

/*
 * What is known about all of the Source's rows at once: 1 if nobody has ever
 * changed one and VDB holds no row of its own, so that Go need not ask which
 * are hidden; 2 if all are hidden.
 */
static int
untouched(Relation r, Snapshot s)
{
	Relation	t;
	int			res;

	if (s->snapshot_type != SNAPSHOT_MVCC || IsolationIsSerializable())
		return 0;
	t = table_open(touched_oid(r->rd_id, 't'), AccessShareLock);
	res = RelationGetNumberOfBlocks(t) == 0;
	table_close(t, NoLock);
	if (res)
		res = RelationGetNumberOfBlocks(r) == 0;
	else
	{
		TList		l;

		tl_open(&l, r, AccessShareLock);
		if (tl_emptied(&l, r, s, NULL))
			res = 2;
		tl_close(&l);
	}
	return res;
}

static void
s_wish(StringInfo b, Relation r, Snapshot s)
{
	Wish	   *w = wish_for(r, s);
	int			u = untouched(r, s);

	pq_sendbyte(b, u);
	pq_sendbyte(b, w && w->values && u == 1 && run.keep == KEEP_NONE);
	pq_sendbyte(b, w && !w->all);
	if (w && !w->all)
		s_cols(b, w->cols);
	sstr(b, w ? w->filter : NULL);
	if (w && w->filter)
		s_cols(b, w->fcols);
}

/*
 * The scans that ended early; whether everything is wanted at once; which rows
 * the statement may come back to, to change or lock them, so that Go keeps them.
 * Then comes the caller's condition.
 */
static void
s_scan(StringInfo b, Relation r, Snapshot s, bool whole)
{
	for_index = excluding = excluding && s->snapshot_type == SNAPSHOT_DIRTY;
	rq_rel(b, 'S', r);
	pq_sendint32(b, nended);
	for (int i = 0; i < nended; i++)
		pq_sendint32(b, ended[i]);
	nended = 0;
	pq_sendbyte(b, whole);
	asked_part = run.keep == KEEP_RECENT && wish_for(r, s) && wish->part;
	pq_sendbyte(b, asked_part ? KEEP_PART : run.keep);
	s_wish(b, r, s);
}

/* rows from "in", behind those the caller still has */
static void
g_page(Pages *p, bool append)
{
	MemoryContext o;
	int			n = pq_getmsgint(&in, 4),
				had = append ? p->n : 0;

	if (!append)
	{
		p->before += p->n;
		p->at = 0;
		MemoryContextReset(p->cxt);
		p->src = NULL;
	}
	o = MemoryContextSwitchTo(p->cxt);
	if (p->src)
		p->src = repalloc_huge(p->src, sizeof(SrcRow) * (had + n + 1));
	else
		p->src = MemoryContextAllocHuge(p->cxt, sizeof(SrcRow) * (n + 1));
	if (pq_getmsgbyte(&in))		/* values only */
		for (int i = 0; i < n; i++)
		{
			SrcRow	   *s = &p->src[had + i];

			memset(s, 0, sizeof(*s));
			s->t = gvals(p->rel);
			ItemPointerSet(&s->t->t_self, SRC_BIT, 1);
			src_header(s->t);
		}
	else
		for (int i = 0; i < n; i++)
		{
			gsrc(p->rel, &p->src[had + i]);
			p->src[had + i].part = p->part;
		}
	p->n = had + n;
	p->id = pq_getmsgint(&in, 4);
	MemoryContextSwitchTo(o);
	if (p->id == 0)
		pages_unlink(p);
}

/* send the request made with s_scan and take the first page; "scan" is reset when the scan ends or starts again */
static void
pages_open(Pages *p, StringInfo b, Relation r, Snapshot s, MemoryContext scan, MemoryContext cxt)
{
	p->rel = r;
	p->snap = s;
	p->cxt = cxt;
	p->n = p->at = 0;
	p->before = 0;
	p->part = asked_part;
	cur.snap = s;
	cur.ndirty = 0;
	rpc(b);
	g_page(p, false);
	if (p->id != 0)
	{
		p->stmt = stmt_now();
		p->linked = true;
		dlist_push_tail(&reading, &p->node);
		p->cb.func = pages_unlink;
		p->cb.arg = p;
		MemoryContextRegisterResetCallback(scan, &p->cb);
	}
}

static void
pages_next(Pages *p, bool append)
{
	StringInfoData b;

	for_index = excluding && p->snap->snapshot_type == SNAPSHOT_DIRTY;
	rq_rel(&b, 'G', p->rel);
	pq_sendint32(&b, p->id);
	cur.snap = p->snap;
	cur.ndirty = 0;
	rpc(&b);
	g_page(p, append);
}

/* a new statement of the client's begins */
static void
drain(void)
{
	TimestampTz now = GetCurrentStatementStartTimestamp();
	Cur			was = cur;		/* the caller may be in the middle of a row */

	if (stmt_of || dlist_is_empty(&reading))
		return;
	for (;;)
	{
		Pages	   *p = NULL;
		dlist_iter	i;

		dlist_foreach(i, &reading)
		{
			p = dlist_container(Pages, node, i.cur);
			if (p->stmt != now)
				break;
			p = NULL;
		}
		if (!p)
			break;
		stmt_of = p->stmt;
		PG_TRY();
		{
			while (p->id != 0)
				pages_next(p, true);
		}
		PG_FINALLY();
		{
			stmt_of = 0;
		}
		PG_END_TRY();
	}
	cur = was;
}

/* another row, or none */
static bool
pages_more(Pages *p)
{
	while (p->at >= p->n && p->id != 0)
	{
		drain();				/* may bring the rest of this very scan */
		if (p->at >= p->n && p->id != 0)
			pages_next(p, false);
	}
	return p->at < p->n;
}

/* ---- merged index scans: stored rows from nbtree, Source rows from Go ---- */
typedef struct
{
	IndexScanDesc inner;
	bool		opened,
				haved,
				dend,			/* nbtree has no more; asking again would restart it */
				recheck;
	ScanDirection dir;
	Pages		p;
	IndexTuple	dtup;
	ItemPointerData dtid;
	MemoryContext cxt,
				page;
	IndexInfo  *ii;
	EState	   *es;
	TupleTableSlot *slot;
}			VScan;

static struct
{
	Oid			rel;
	SrcRow		row;
}			last;				/* the Source row an index scan returned last */

static IndexScanDesc
v_beginscan(Relation idx, int nkeys, int norder)
{
	IndexScanDesc s = RelationGetIndexScan(idx, nkeys, norder);
	VScan	   *v = palloc0(sizeof(VScan));

	v->inner = nbt.ambeginscan(idx, nkeys, norder);
	v->inner->parallel_scan = NULL;
	v->inner->xs_temp_snap = false;
	v->cxt = AllocSetContextCreate(CurrentMemoryContext, "vdb index scan", ALLOCSET_DEFAULT_SIZES);
	v->page = AllocSetContextCreate(CurrentMemoryContext, "vdb Source rows", ALLOCSET_DEFAULT_SIZES);
	v->ii = BuildIndexInfo(idx);
	v->es = CreateExecutorState();
	s->opaque = v;
	s->xs_itupdesc = RelationGetDescr(idx);
	return s;
}

static void
v_rescan(IndexScanDesc s, ScanKey keys, int nkeys, ScanKey ob, int nob)
{
	VScan	   *v = s->opaque;

	if (keys && s->numberOfKeys > 0)
		memmove(s->keyData, keys, s->numberOfKeys * sizeof(ScanKeyData));
	v->inner->heapRelation = s->heapRelation;
	v->inner->xs_snapshot = s->xs_snapshot;
	v->inner->xs_want_itup = true;
	v->inner->ignore_killed_tuples = false;
	nbt.amrescan(v->inner, s->keyData, s->numberOfKeys, NULL, 0);
	v->opened = v->haved = v->dend = v->recheck = false;
	pages_end(&v->p);
	v->p.n = v->p.at = 0;
	v->p.src = NULL;
	MemoryContextReset(v->page);
	MemoryContextReset(v->cxt);
}

static void
v_endscan(IndexScanDesc s)
{
	VScan	   *v = s->opaque;

	pages_end(&v->p);
	nbt.amendscan(v->inner);
	if (v->slot)
		ExecDropSingleTupleTableSlot(v->slot);
	FreeExecutorState(v->es);
	MemoryContextDelete(v->cxt);
	MemoryContextDelete(v->page);
	pfree(v);
}

/* the index as SQL: each column or expression, its order, and its predicate */
static void
s_index_new(StringInfo b, Relation idx)
{
	int			n = IndexRelationGetNumberOfKeyAttributes(idx);
	bool		nul;
	Datum		p = SysCacheGetAttr(INDEXRELID, idx->rd_indextuple, Anum_pg_index_indpred, &nul);

	pq_sendint32(b, n);
	for (int i = 0; i < n; i++)
	{
		sstr(b, TextDatumGetCString(DirectFunctionCall3(pg_get_indexdef_ext, ObjectIdGetDatum(idx->rd_id), Int32GetDatum(i + 1), BoolGetDatum(false))));
		pq_sendbyte(b, idx->rd_indoption[i]);
	}
	sstr(b, nul ? NULL : TextDatumGetCString(DirectFunctionCall2(pg_get_expr, p, ObjectIdGetDatum(idx->rd_index->indrelid))));
}

static void
s_index(StringInfo b, Relation idx)
{
	describe(b, idx, s_index_new);
}

/*
 * What a write says of the table's unique indexes, so that Go can answer the
 * Source's half of their checks with it. An index with an expression or a
 * condition, and a deferred one, asks for itself later.
 */
enum { V_FREE, V_TAKEN, V_ASK };
static struct
{
	Oid			rel;
	ItemPointerData tid;
	int			n;
	Oid			idx[INDEX_MAX_KEYS];
	uint8		verdict[INDEX_MAX_KEYS];
	/* COPY: the rows of a batch, whose index entries come afterwards */
	ItemPointerData *many;
	int			nmany,
				maxmany,
				at;
	Oid			refused_rel;	/* the row and index the Source has the key of */
	ItemPointerData refused;
	Oid			by;
}			checks;

/* a type's name for a cast that leaves the value whole: "character" would be character(1) */
#define tyname(ty) format_type_extended(ty, -1, FORMAT_TYPE_TYPEMOD_GIVEN | FORMAT_TYPE_FORCE_QUALIFY)

/* the type of an index's key; a "name" is kept in an index in another form */
static Oid
key_type(Relation idx, int i)
{
	Oid			ty = TupleDescAttr(RelationGetDescr(idx), i)->atttypid;

	return ty == CSTRINGOID ? NAMEOID : ty;
}

static void
s_key(StringInfo b, Relation idx, int i, Datum v)
{
	Oid			ty = key_type(idx, i);

	sstr(b, outtext(ty, v));
	sstr(b, tyname(ty));
}

static bool
simple_unique(Relation i)
{
	Form_pg_index x = i->rd_index;

	return i->rd_rel->relam == BTREE_AM_OID && x->indisunique && x->indimmediate && x->indisready &&
		!x->indnullsnotdistinct && heap_attisnull(i->rd_indextuple, Anum_pg_index_indpred, NULL) &&
		heap_attisnull(i->rd_indextuple, Anum_pg_index_indexprs, NULL);
}

static void
s_checks(StringInfo b, Relation r, TupleTableSlot *old, TupleTableSlot *new)
{
	List	   *l = RelationGetIndexList(r);
	ListCell   *lc;
	int			at = b->len;

	checks.rel = InvalidOid;
	checks.n = checks.nmany = 0;
	pq_sendbyte(b, 0);
	foreach(lc, l)
	{
		Relation	i = RelationIdGetRelation(lfirst_oid(lc));
		Form_pg_index x = i->rd_index;
		int			n = IndexRelationGetNumberOfKeyAttributes(i);
		bool		same = old != NULL,
					anynull = false;

		if (checks.n == INDEX_MAX_KEYS || !simple_unique(i))
		{
			RelationClose(i);
			continue;
		}
		for (int k = 0; k < n; k++)
		{
			AttrNumber	a = x->indkey.values[k];
			CompactAttribute *c = TupleDescCompactAttr(RelationGetDescr(r), a - 1);
			bool		n1,
						n2 = false;
			Datum		v = slot_getattr(new, a, &n1);
			Datum		w = old ? slot_getattr(old, a, &n2) : 0;

			anynull |= n1;
			same = same && !n1 && !n2 && datumIsEqual(v, w, c->attbyval, c->attlen);
		}
		if (!anynull)
		{
			checks.idx[checks.n++] = i->rd_id;
			pq_sendbyte(b, same);	/* the row keeps this key */
			if (!same)
			{
				s_index(b, i);
				for (int k = 0; k < n; k++)
				{
					bool		nu;

					s_key(b, i, k, slot_getattr(new, x->indkey.values[k], &nu));
				}
			}
		}
		RelationClose(i);
	}
	list_free(l);
	b->data[at] = checks.n;
}

static void
g_checks(void)
{
	for (int i = 0; i < checks.n; i++)
		checks.verdict[i] = pq_getmsgbyte(&in);
}

static int
verdict(Relation r, Relation idx, ItemPointer tid)
{
	bool		known = checks.rel == r->rd_id && ItemPointerEquals(&checks.tid, tid);

	if (checks.rel == r->rd_id && checks.nmany > 0)
	{
		for (int i = 0; i < checks.nmany && !known; i++)
			if (ItemPointerEquals(&checks.many[(checks.at + i) % checks.nmany], tid))
			{
				checks.at = (checks.at + i) % checks.nmany;
				known = true;
			}
		if (known && checks.by == idx->rd_id && ItemPointerEquals(&checks.refused, tid))
			return V_TAKEN;
	}
	if (known)
		for (int i = 0; i < checks.n; i++)
			if (checks.idx[i] == idx->rd_id)
				return checks.verdict[i];
	return V_ASK;
}

static bool ahead_answers(IndexScanDesc s, ScanDirection dir, Pages *p);

static void
v_source(IndexScanDesc s, ScanDirection dir)
{
	VScan	   *v = s->opaque;
	Relation	idx = s->indexRelation;
	StringInfoData b,
				k;
	int			nk = 0,
				neq;
	Bitmapset  *eq = NULL;

	for (int i = 0; i < s->numberOfKeys; i++)
		if ((s->keyData[i].sk_flags & (SK_ISNULL | SK_SEARCHNULL | SK_SEARCHNOTNULL)) == SK_ISNULL)
			return;				/* nothing equals NULL */
	if (ahead_answers(s, dir, &v->p))
		return;
	initStringInfo(&k);
	for (int i = 0; i < s->numberOfKeys; i++)
	{
		ScanKey		key = &s->keyData[i];
		Oid			ty;

		if (key->sk_flags & SK_ROW_HEADER)
		{
			v->recheck = true;
			continue;
		}
		nk++;
		pq_sendint16(&k, key->sk_attno - 1);
		if (key->sk_flags & (SK_SEARCHNULL | SK_SEARCHNOTNULL | SK_ISNULL))
		{
			pq_sendbyte(&k, key->sk_flags & SK_SEARCHNULL ? 'n' : key->sk_flags & SK_SEARCHNOTNULL ? 'v' : 'f');
			continue;
		}
		ty = OidIsValid(key->sk_subtype) ? key->sk_subtype : idx->rd_opcintype[key->sk_attno - 1];
		if (key->sk_flags & SK_SEARCHARRAY)
			ty = get_array_type(ty);
		pq_sendbyte(&k, key->sk_flags & SK_SEARCHARRAY ? 'a' : 'o');
		pq_sendbyte(&k, key->sk_strategy);
		if (key->sk_strategy == BTEqualStrategyNumber && !(key->sk_flags & SK_SEARCHARRAY))
			eq = bms_add_member(eq, key->sk_attno);
		sstr(&k, outtext(ty, key->sk_argument));
		sstr(&k, tyname(ty));
	}
	/* a whole unique key finds one row: no need to keep a place on the Source */
	neq = bms_num_members(eq);
	excluding = idx->rd_index->indisexclusion;
	s_scan(&b, s->heapRelation, s->xs_snapshot, idx->rd_index->indisunique && neq == IndexRelationGetNumberOfKeyAttributes(idx));
	pq_sendbyte(&b, 1);
	s_index(&b, idx);
	pq_sendbyte(&b, ScanDirectionIsBackward(dir));
	pq_sendint32(&b, nk);
	appendBinaryStringInfo(&b, k.data, k.len);
	pages_open(&v->p, &b, s->heapRelation, s->xs_snapshot, v->cxt, v->page);
}

static IndexTuple
src_itup(IndexScanDesc s, HeapTuple t)
{
	VScan	   *v = s->opaque;
	Datum		vals[INDEX_MAX_KEYS];
	bool		nulls[INDEX_MAX_KEYS];
	IndexTuple	it;
	MemoryContext o;

	if (!v->slot)
	{
		o = MemoryContextSwitchTo(GetMemoryChunkContext(v));
		v->slot = MakeSingleTupleTableSlot(RelationGetDescr(s->heapRelation), &TTSOpsHeapTuple);
		MemoryContextSwitchTo(o);
	}
	ExecStoreHeapTuple(t, v->slot, false);
	GetPerTupleExprContext(v->es)->ecxt_scantuple = v->slot;
	FormIndexDatum(v->ii, v->slot, v->es, vals, nulls);
	it = index_form_tuple(RelationGetDescr(s->indexRelation), vals, nulls);
	it->t_tid = t->t_self;
	return it;
}

/* PostgreSQL's own comparison functions order a stored entry against a Source row */
static int
cmp_itup(Relation idx, IndexTuple a, IndexTuple b)
{
	for (int i = 1; i <= IndexRelationGetNumberOfKeyAttributes(idx); i++)
	{
		bool		na,
					nb;
		Datum		x = index_getattr(a, i, RelationGetDescr(idx), &na);
		Datum		y = index_getattr(b, i, RelationGetDescr(idx), &nb);
		int			opt = idx->rd_indoption[i - 1],
					c;

		if (na && nb)
			continue;
		if (na || nb)
			return (na == ((opt & INDOPTION_NULLS_FIRST) != 0)) ? -1 : 1;
		c = DatumGetInt32(FunctionCall2Coll(index_getprocinfo(idx, i, BTORDER_PROC), idx->rd_indcollation[i - 1], x, y));
		if (c)
			return (opt & INDOPTION_DESC) ? -c : c;
	}
	return 0;
}

static bool
v_gettuple(IndexScanDesc s, ScanDirection dir)
{
	VScan	   *v = s->opaque;
	MemoryContext o = MemoryContextSwitchTo(v->cxt);
	bool		take_s;
	IndexTuple	sit = NULL;

	if (!v->opened)
	{
		v->opened = true;
		v->dir = dir;
		v->inner->xs_snapshot = s->xs_snapshot;
		v_source(s, dir);
	}
	if (dir != v->dir)
		ereport(ERROR, (errcode(ERRCODE_FEATURE_NOT_SUPPORTED), errmsg("VDB cannot move backwards through this index; use ORDER BY in the other direction")));
	if (!v->haved && !v->dend)
	{
		if (nbt.amgettuple(v->inner, dir))
		{
			v->haved = true;
			v->dtup = CopyIndexTuple(v->inner->xs_itup);
			v->dtid = v->inner->xs_heaptid;
		}
		else
			v->dend = true;
	}
	if (pages_more(&v->p))
		sit = src_itup(s, v->p.src[v->p.at].t);
	MemoryContextSwitchTo(o);
	if (!v->haved && !sit)
		return false;
	if (v->haved && sit)
	{
		int			c = cmp_itup(s->indexRelation, sit, v->dtup);

		take_s = ScanDirectionIsBackward(dir) ? c >= 0 : c <= 0;
	}
	else
		take_s = sit != NULL;
	s->xs_recheck = v->recheck;
	if (take_s)
	{
		last.rel = s->heapRelation->rd_id;
		last.row = v->p.src[v->p.at++];
		s->xs_itup = sit;
		s->xs_heaptid = last.row.t->t_self;
	}
	else
	{
		s->xs_itup = v->dtup;
		s->xs_heaptid = v->dtid;
		v->haved = false;
	}
	return true;
}

/* PostgreSQL's own error for a key that a Source row has */
static void
duplicate(Relation r, Relation idx, Datum *vals, bool *nulls)
{
	ereport(ERROR, (errcode(ERRCODE_UNIQUE_VIOLATION),
					errmsg("duplicate key value violates unique constraint \"%s\"", RelationGetRelationName(idx)),
					errdetail("Key %s already exists.", BuildIndexValueDescription(idx, vals, nulls)),
					errtableconstraint(r, RelationGetRelationName(idx))));
}

static int
position_of(List *l, Oid o)
{
	int			i = 0;

	while (i < list_length(l) && list_nth_oid(l, i) != o)
		i++;
	return i;
}

/* the order in which a row's unique indexes are checked */
static bool
comes_after(Relation r, Oid a, Oid b)
{
	List	   *l = RelationGetIndexList(r);
	bool		res = position_of(l, a) > position_of(l, b);

	list_free(l);
	return res;
}

/*
 * A key taken by a stored row fails the statement. Rows before it in the batch
 * come first: if the Source has the key of one of those, that is the error.
 */
static bool
insert_after_batch(Relation idx, Datum *vals, bool *nulls, ItemPointer tid, Relation heaprel,
				   IndexUniqueCheck chk, bool unchanged, IndexInfo *ii)
{
	MemoryContext cxt = CurrentMemoryContext;
	volatile bool res = false;

	PG_TRY();
	{
		res = nbt.aminsert(idx, vals, nulls, tid, heaprel, chk, unchanged, ii);
	}
	PG_CATCH();
	{
		ErrorData  *err;

		MemoryContextSwitchTo(cxt);
		if (geterrcode() != ERRCODE_UNIQUE_VIOLATION)
			PG_RE_THROW();
		err = CopyErrorData();
		FlushErrorState();
		if (flush_quietly() && !(ItemPointerEquals(&checks.refused, tid) && comes_after(heaprel, checks.by, idx->rd_id)))
			refuse();
		ReThrowError(err);
	}
	PG_END_TRY();
	return res;
}

static bool
v_insert(Relation idx, Datum *vals, bool *nulls, ItemPointer tid, Relation heaprel,
		 IndexUniqueCheck chk, bool unchanged, IndexInfo *ii)
{
	bool		maybe = false;

	/* no entry of an older version is here, so nbtree need not look for one to clean up */
	if (unchanged && ItemPointerIsValid(&first_version) && ItemPointerEquals(tid, &first_version))
		unchanged = false;
	if (chk != UNIQUE_CHECK_NO)
	{
		int			n = IndexRelationGetNumberOfKeyAttributes(idx);
		bool		anynull = false;

		for (int i = 0; i < n; i++)
			anynull |= nulls[i];
		if (!anynull)
		{
			StringInfoData b;
			int			st = verdict(heaprel, idx, tid);

			/* the Source's half of the check; nbtree does the other */
			if (st == V_ASK)
			{
				rq_rel(&b, 'P', heaprel);
				s_index(&b, idx);
				for (int i = 0; i < n; i++)
					s_key(&b, idx, i, vals[i]);
				pq_sendbyte(&b, chk != UNIQUE_CHECK_PARTIAL);
				rpc(&b);
				st = pq_getmsgbyte(&in);
			}
			if (st && chk == UNIQUE_CHECK_PARTIAL)
				maybe = true;
			else if (st)
				duplicate(heaprel, idx, vals, nulls);
		}
		if (batched_rows() > 0)
			return insert_after_batch(idx, vals, nulls, tid, heaprel, chk, unchanged, ii);
	}
	return nbt.aminsert(idx, vals, nulls, tid, heaprel, chk, unchanged, ii) && !maybe;
}

static void
patch_indexes(Relation r, bool check)
{
	List	   *l = RelationGetIndexList(r);
	ListCell   *lc;

	foreach(lc, l)
	{
		Relation	i = RelationIdGetRelation(lfirst_oid(lc));

		if (i->rd_rel->relam == BTREE_AM_OID && i->rd_indam->amgettuple != v_gettuple)
		{
			if (check && i->rd_refcnt > 1)
				ereport(ERROR, (errmsg("index \"%s\" is open without the Source", RelationGetRelationName(i))));
			memcpy(i->rd_indam, &vbt, sizeof(vbt));
		}
		RelationClose(i);
	}
	list_free(l);
}

/* ---- table access method: PostgreSQL's heap, with the Source's rows in front ---- */
typedef struct
{
	TableScanDescData base;
	TableScanDesc inner;
	Pages		p;
	int			at;				/* -1 before the Source's rows, p.n after them */
	int64		counted;		/* rows of which only the number matters */
	bool		read,
				whole;			/* the scan may go back, or starts again: it keeps every row */
	MemoryContext cxt,
				page;
}			TScan;

#define NATIVE_SCANS (SO_TYPE_ANALYZE | SO_TYPE_SAMPLESCAN | SO_TYPE_BITMAPSCAN | SO_TYPE_TIDRANGESCAN | SO_TYPE_TIDSCAN)
#define merges(r, flags) (is_vdb(r) && ((flags) & NATIVE_SCANS) == 0 && mirrored(r))

/* vdb.records.merged, for a stored row PostgreSQL is about to return */
static void
merged_hook(Relation r, TupleTableSlot *slot, Snapshot s)
{
	StringInfoData b;
	HeapTuple	t,
				old;
	bool		fr;

	if (sock < 0 && IsTransactionState())
		hello();
	if (!want_merged || !s || s->snapshot_type != SNAPSHOT_MVCC || !is_vdb(r) || run.emptied == r->rd_id)
		return;
	rq_rel(&b, 'm', r);
	srow(&b, r, slot);
	rpc(&b);
	if (pq_getmsgbyte(&in))
		return;
	t = gvals(r);
	old = ExecFetchSlotHeapTuple(slot, false, &fr);
	t->t_self = old->t_self;
	t->t_data->t_ctid = old->t_data->t_ctid;
	t->t_data->t_choice.t_heap = old->t_data->t_choice.t_heap;
	ExecForceStoreHeapTuple(t, slot, false);
	ExecMaterializeSlot(slot);
}

static const TupleTableSlotOps *
t_slot(Relation r)
{
	if (is_vdb(r) && mirrored(r))
		patch_indexes(r, false);
	return heap->slot_callbacks(r);
}

static TableScanDesc
t_begin(Relation r, Snapshot s, int nk, struct ScanKeyData *k, ParallelTableScanDesc p, uint32 flags)
{
	TScan	   *t;

	if (!merges(r, flags))
		return heap->scan_begin(r, s, nk, k, p, flags);
	t = palloc0(sizeof(TScan));
	t->base.rs_rd = r;
	t->base.rs_snapshot = s;
	t->base.rs_flags = flags;
	t->inner = heap->scan_begin(r, s, nk, k, NULL, flags & ~SO_TEMP_SNAPSHOT);
	t->at = -1;
	t->whole = run.back;
	t->read = run.emptied == r->rd_id;
	t->cxt = AllocSetContextCreate(CurrentMemoryContext, "vdb scan", ALLOCSET_DEFAULT_SIZES);
	t->page = AllocSetContextCreate(CurrentMemoryContext, "vdb Source rows", ALLOCSET_DEFAULT_SIZES);
	return &t->base;
}

static void
t_end(TableScanDesc s)
{
	TScan	   *t = (TScan *) s;

	if (!merges(s->rs_rd, s->rs_flags))
	{
		heap->scan_end(s);
		return;
	}
	pages_end(&t->p);
	heap->scan_end(t->inner);
	if (s->rs_flags & SO_TEMP_SNAPSHOT)
		UnregisterSnapshot(s->rs_snapshot);
	MemoryContextDelete(t->cxt);
	MemoryContextDelete(t->page);
	pfree(s);
}

static void
t_rescan(TableScanDesc s, struct ScanKeyData *k, bool a, bool b, bool c, bool d)
{
	if (!merges(s->rs_rd, s->rs_flags))
		heap->scan_rescan(s, k, a, b, c, d);
	else
	{
		TScan	   *t = (TScan *) s;

		if (t->read && (t->p.before > 0 || t->p.id != 0 || !t->p.src))
		{
			pages_end(&t->p);	/* its first rows are gone: read them all this time */
			MemoryContextReset(t->cxt);
			t->read = false;
		}
		t->whole = true;
		t->at = -1;
		heap->scan_rescan(t->inner, k, a, b, c, d);
	}
}

/* how many of the Source's rows count; -1: read them */
static int64
count_src(Relation r, Snapshot s)
{
	StringInfoData b;

	rq_rel(&b, 'c', r);
	pq_sendbyte(&b, untouched(r, s));
	cur.snap = s;
	cur.ndirty = 0;
	rpc(&b);
	return pq_getmsgint64(&in);
}

static bool
t_next(TableScanDesc s, ScanDirection dir, TupleTableSlot *slot)
{
	TScan	   *t = (TScan *) s;
	bool		back = ScanDirectionIsBackward(dir);

	if (wish_for(s->rs_rd, s->rs_snapshot))
		owed = NULL;
	if (!merges(s->rs_rd, s->rs_flags))
	{
		if (!heap->scan_getnextslot(s, dir, slot))
			return false;
		merged_hook(s->rs_rd, slot, s->rs_snapshot);
		return true;
	}
	if (!t->read && !back && !t->whole && wish_for(s->rs_rd, s->rs_snapshot) && wish->count)
	{
		t->counted = count_src(s->rs_rd, s->rs_snapshot);
		if (t->counted >= 0)
			t->read = true;
		else
			t->counted = 0;
	}
	if (t->counted > 0)
	{
		t->counted--;
		ExecStoreAllNullTuple(slot);
		return true;
	}
	if (altering && slot->tts_tupleDescriptor != RelationGetDescr(s->rs_rd))
	{
		old_rel = s->rs_rd->rd_id;
		old_desc = slot->tts_tupleDescriptor;
	}
	if (!t->read)
	{
		StringInfoData b;

		s_scan(&b, s->rs_rd, s->rs_snapshot, t->whole || back);
		pq_sendbyte(&b, 0);
		pages_open(&t->p, &b, s->rs_rd, s->rs_snapshot, t->cxt, t->page);
		t->read = true;
		if (back)
			t->at = t->p.n;
	}
	if (!back && t->at < t->p.n)
	{
		t->at++;
		if (t->at == t->p.n && t->p.id != 0)
		{
			t->p.at = t->at;
			t->at = pages_more(&t->p) ? t->p.at : t->p.n;
		}
	}
	if (t->at == t->p.n)
	{
		if (heap->scan_getnextslot(t->inner, dir, slot))
		{
			merged_hook(s->rs_rd, slot, s->rs_snapshot);
			return true;
		}
		if (!back)
			return false;
	}
	if (back && t->p.before > 0)
		elog(ERROR, "a scan of the Source went back without notice");
	if (back && t->at >= 0)
		t->at--;
	if (t->at < 0)
	{
		ExecClearTuple(slot);
		return false;
	}
	store_src(t->p.src[t->at].t, slot);
	old_desc = NULL;
	if (run.keep != KEEP_NONE)
	{
		if (wish_for(s->rs_rd, s->rs_snapshot) && wish->ps->plan->qual != NIL)
			owed = &t->p.src[t->at];
		else
			remember(s->rs_rd, &t->p.src[t->at]);
	}
	return true;
}

static struct IndexFetchTableData *
t_ifbegin(Relation r)
{
	if (is_vdb(r) && mirrored(r))
		patch_indexes(r, true);
	return heap->index_fetch_begin(r);
}

/* read a Source row back by its address */
static bool
fetch_src(Relation r, ItemPointer tid, Snapshot s, SrcRow *row)
{
	StringInfoData b;
	SrcRow	   *g = s ? NULL : remembered(r, tid);

	if (g && !g->part)
	{
		*row = *g;
		return true;
	}
	for_index = excluding && s && s->snapshot_type == SNAPSHOT_DIRTY;
	rq_rel(&b, 'F', r);
	pq_sendint32(&b, ItemPointerGetBlockNumberNoCheck(tid) & ~SRC_BIT);
	pq_sendint16(&b, ItemPointerGetOffsetNumberNoCheck(tid));
	pq_sendbyte(&b, s != NULL);	/* ask Go whether the row still counts */
	cur.snap = s;
	cur.ndirty = 0;
	rpc(&b);
	if (!pq_getmsgbyte(&in))
		return false;
	gsrc(r, row);
	remember(r, row);
	return true;
}

static bool
src_visible(Relation r, ItemPointer tid, Snapshot s, TupleTableSlot *slot)
{
	SrcRow		row;

	if (!fetch_src(r, tid, s->snapshot_type == SNAPSHOT_ANY ? NULL : s, &row))
		return false;
	if (s->snapshot_type != SNAPSHOT_ANY)
		ssi_read(r, row.hash, s);
	if (s->snapshot_type == SNAPSHOT_DIRTY)
	{
		s->xmin = InvalidTransactionId;
		s->xmax = cur.ndirty ? cur.dirtyx[0] : InvalidTransactionId;
		s->speculativeToken = 0;
	}
	if (slot)
	{
		store_src(row.t, slot);
	}
	return true;
}

static bool
t_iftuple(struct IndexFetchTableData *d, ItemPointer tid, Snapshot s, TupleTableSlot *slot, bool *again, bool *dead)
{
	if (!is_src(tid) || !is_vdb(d->rel))
	{
		if (!heap->index_fetch_tuple(d, tid, s, slot, again, dead))
			return false;
		merged_hook(d->rel, slot, s);
		return true;
	}
	*again = false;
	if (dead)
		*dead = false;
	if (last.rel != d->rel->rd_id || !last.row.t || !ItemPointerEquals(&last.row.t->t_self, tid))
		return src_visible(d->rel, tid, s, slot);
	if (s->snapshot_type == SNAPSHOT_DIRTY)
	{
		s->xmin = InvalidTransactionId;
		s->xmax = last.row.dirty;
		s->speculativeToken = 0;
	}
	ssi_read(d->rel, last.row.hash, s);
	store_src(last.row.t, slot);
	if (run.keep != KEEP_NONE)
		remember(d->rel, &last.row);
	last.row.t = NULL;
	return true;
}

static bool
t_fetchver(Relation r, ItemPointer tid, Snapshot s, TupleTableSlot *slot)
{
	return is_src(tid) && is_vdb(r) ? src_visible(r, tid, s, slot) : heap->tuple_fetch_row_version(r, tid, s, slot);
}

static bool
t_satisfies(Relation r, TupleTableSlot *slot, Snapshot s)
{
	return is_src(&slot->tts_tid) && is_vdb(r) ? src_visible(r, &slot->tts_tid, s, NULL) : heap->tuple_satisfies_snapshot(r, slot, s);
}

static bool
t_tidvalid(TableScanDesc s, ItemPointer tid)
{
	if (is_src(tid))
		return is_vdb(s->rs_rd) && mirrored(s->rs_rd);
	return heap->tuple_tid_valid(s, tid);
}

/* WHERE CURRENT OF: the version of the cursor's row that the snapshot sees now */
static void
t_latest(TableScanDesc sc, ItemPointer tid)
{
	Relation	r = sc->rs_rd;
	SrcRow		row;
	TList		l;
	HeapTuple	t;
	Buffer		buf;
	ItemPointerData to;
	bool		found = false;

	if (is_src(tid) && is_vdb(r))
	{
		if (!fetch_src(r, tid, NULL, &row))
			return;
		tl_open(&l, r, AccessShareLock);
		tl_find(&l, row.key, row.klen);
		while ((t = tl_next(&l, &buf)) != NULL)
		{
			bool		nu;
			Datum		d = heap_getattr(t, 3, RelationGetDescr(l.t), &nu);

			LockBuffer(buf, BUFFER_LOCK_SHARE);
			if (!nu && HeapTupleSatisfiesVisibility(t, sc->rs_snapshot, buf))
			{
				to = *DatumGetItemPointer(d);
				found = ItemPointerIsValid(&to) && ItemPointerGetOffsetNumberNoCheck(&to) != 0;
			}
			LockBuffer(buf, BUFFER_LOCK_UNLOCK);
		}
		tl_close(&l);
		if (!found)
			return;
		*tid = to;
	}
	heap->tuple_get_latest_tid(sc, tid);
}

/*
 * ---- writes in batches ----
 * A statement that writes many rows stores each as it comes and tells Go of
 * them together. Go has said beforehand, for the table, which rows that is all
 * right for (its terms): new rows, and rows nobody else has touched. Any other
 * row goes to Go by itself, as before. A batch is sent when it is full, before
 * any other request, and at the end of the statement, so Go learns everything
 * in the order it happened. If Go refuses a row, the statement fails.
 *
 * Go raises the event of a write only once the write stands, with its index
 * entries. PostgreSQL adds those after the row, and one may fail. So a batch is
 * sent when the next row begins, not when it is full. If Go has to be asked
 * before that, the batch goes along unsettled. Then, and after a row that goes
 * by itself, stored() tells Go that the write stands. If it was undone, Go
 * learns that from the rollback, and raises nothing.
 */
static struct
{
	StringInfoData b;
	MemoryContext cxt;
	int			n;
	int			max;
	Oid			rel;			/* the table the last rows are about */
	Oid			told[1024];		/* the indexes described in it */
	int			ntold;
	bool		full;
	bool		copying;		/* the rows of a COPY get their index entries later, together */
	MemoryContext row;			/* scratch, for one row */
	bool		quiet;			/* leave a refused key to the index insert that comes to it */
	struct
	{
		Oid			rel;
		ItemPointerData tid;
	}		   *rows;
}			batch;

/* the batch before it, while Go still works on it */
static struct
{
	bool		out;
	MemoryContext cxt;
	void	   *rows;
}			sent;

static bool
user_function(Oid f, void *none)
{
	return f >= FirstNormalObjectId;
}

static bool
calls_user(Node *n, void *none)
{
	if (n == NULL)
		return false;
	if (check_functions_in_node(n, user_function, none))
		return true;
	return expression_tree_walker(n, calls_user, none);
}

/*
 * A client's function that runs with each row could look at the table before Go
 * has accepted the rows, and catch the error that they cause.
 */
static bool
usable(Relation r)
{
	TupleDesc	d = RelationGetDescr(r);
	List	   *l;
	ListCell   *lc;
	bool		ok = true;

	if (r->rd_rel->relispartition && calls_user((Node *) RelationGetPartitionQual(r), NULL))
		return false;
	if (d->constr)
	{
		for (int i = 0; i < d->constr->num_check; i++)
			if (calls_user(stringToNode(d->constr->check[i].ccbin), NULL))
				return false;
		for (int i = 0; i < d->natts; i++)
			if (TupleDescAttr(d, i)->attgenerated && calls_user(build_column_default(r, i + 1), NULL))
				return false;
	}
	l = RelationGetIndexList(r);
	foreach(lc, l)
	{
		Relation	i = RelationIdGetRelation(lfirst_oid(lc));

		ok = ok && !calls_user((Node *) RelationGetIndexExpressions(i), NULL) &&
			!calls_user((Node *) RelationGetIndexPredicate(i), NULL);
		RelationClose(i);
	}
	list_free(l);
	return ok;
}

/*
 * Go's terms for a table, or NULL when this statement's rows go one by one. op is
 * the statement's, or 'E': a DELETE of every row at once.
 */
static Terms *
terms_of(Relation r, char op)
{
	Terms	   *t = &terms[r->rd_id % NDESC];
	TriggerDesc *g = r->trigdesc;

	if (run.op != (op == 'E' ? 'D' : op))
		return NULL;
	if (g && (op == 'I' ? g->trig_insert_before_row || g->trig_insert_instead_row :
			  op == 'U' ? g->trig_update_before_row || g->trig_update_instead_row :
			  g->trig_delete_before_row || g->trig_delete_instead_row))
		return NULL;
	if (desc_stale || t->oid != r->rd_id)
	{
		StringInfoData b;
		Terms		x = {0};

		x.usable = usable(r);
		rq_rel(&b, 'O', r);
		rpc(&b);
		x.may = pq_getmsgbyte(&in);
		x.rows = pq_getmsgint(&in, 4);
		x.bytes = pq_getmsgint(&in, 4);
		x.nident = pq_getmsgint(&in, 4);
		for (int i = 0; i < x.nident; i++)
			x.ident[i] = pq_getmsgint(&in, 4);
		x.oid = desc_stale ? InvalidOid : r->rd_id;	/* news came while it was asked */
		*t = x;
	}
	return t->usable && (t->may & (op == 'I' ? 1 : op == 'U' ? 2 : op == 'D' ? 4 : 8)) ? t : NULL;
}

/* what one row needs while it is written is freed with the next */
static MemoryContext
scratch(void)
{
	if (!batch.row)
		batch.row = AllocSetContextCreate(TopMemoryContext, "vdb row", ALLOCSET_DEFAULT_SIZES);
	MemoryContextReset(batch.row);
	return MemoryContextSwitchTo(batch.row);
}

static bool collect(void);
static void send_batch(bool settled);

static void
row_open(void)
{
	open_write = true;
	open_context = error_context_stack;
	open_trigger = trigger_depth();
}

/* begin the next row of the batch */
static StringInfo
batch_row(Relation r)
{
	StringInfo	b = &batch.b;

	if (!batch.copying)
		stored();
	if (batch.n > 0 && batch.full)
	{
		if (collect())
			send_batch(!batch.copying);
		else
			batch.n = 0;
	}
	if (!batch.cxt)
		batch.cxt = AllocSetContextCreate(TopMemoryContext, "vdb batch", ALLOCSET_DEFAULT_SIZES);
	if (batch.n == 0)
	{
		MemoryContext o;

		MemoryContextReset(batch.cxt);
		o = MemoryContextSwitchTo(batch.cxt);
		initStringInfo(b);
		batch.max = 64;
		batch.rows = palloc(sizeof(*batch.rows) * batch.max);
		MemoryContextSwitchTo(o);
		batch.rel = InvalidOid;
		batch.ntold = 0;
	}
	if (batch.rel != r->rd_id)
	{
		pq_sendbyte(b, 't');
		describe(b, r, s_table);
		/* triggers and foreign keys read the old rows when the statement is done */
		pq_sendbyte(b, r->trigdesc != NULL);
		pq_sendbyte(b, mirrored(r) && all_gone(r));
		batch.rel = r->rd_id;
	}
	if (batch.n == batch.max)
		batch.rows = repalloc(batch.rows, sizeof(*batch.rows) * (batch.max *= 2));
	return b;
}

static void
batch_done(Relation r, ItemPointer tid, Terms *t)
{
	batch.rows[batch.n].rel = r->rd_id;
	batch.rows[batch.n].tid = *tid;
	batch.n++;
	batch.full = batch.n >= t->rows || (t->bytes > 0 && batch.b.len >= t->bytes);
}

static int
batched_rows(void)
{
	return batch.n + sent.out;
}

/*
 * Hand the batch to Go and go on: Go works on it while the next one fills. Its
 * answer is collected before anything else is asked, and at the latest when the
 * statement ends. A row it refuses fails the statement, as it would at once.
 */
static void
send_batch(bool settled)
{
	StringInfoData b;
	MemoryContext cxt = sent.cxt;
	Cur			was = cur;		/* the caller may be in the middle of a row */

	batch.n = 0;
	rq(&b, 'W');
	pq_sendbyte(&b, settled);
	appendBinaryStringInfo(&b, batch.b.data, batch.b.len);
	put(&b);
	pfree(b.data);
	cur = was;
	sent.out = true;
	if (!settled)
		row_open();
	sent.rows = batch.rows;
	sent.cxt = batch.cxt;
	batch.cxt = cxt;
}

/* wait for Go's answer on the batch that was sent; false if it refused a row and the caller is to say so */
static bool
collect(void)
{
	int			row;
	Cur			was = cur;

	if (!sent.out)
		return true;
	sent.out = false;
	cur.snap = NULL;
	(void) answer(false);
	cur = was;
	if (!pq_getmsgbyte(&in))
		return true;
	row = pq_getmsgint(&in, 4);
	checks.refused_rel = ((typeof(batch.rows)) sent.rows)[row].rel;
	checks.refused = ((typeof(batch.rows)) sent.rows)[row].tid;
	checks.by = pq_getmsgint(&in, 4);
	if (!batch.quiet)
		refuse();
	return false;
}

/* everything stored so far reaches Go, and Go has agreed to it */
static void
flush_as(bool settled)
{
	if (settled)
		stored();
	if (!collect())
		batch.n = 0;
	if (batch.n == 0)
		return;
	send_batch(settled);
	(void) collect();
}

static void
flush(void)
{
	flush_as(true);
}

/* the last write has its index entries, and nothing is left that could undo it alone */
static void
stored(void)
{
	if (!open_write)
		return;
	open_write = false;
	(void) collect();
	post_simple('V');
}

/* the same at the end of a statement: what a plug-in says to it still fails the statement */
static void
flush_and_hear(void)
{
	if (inside_write())
		return;
	if (want_writes && open_write && batch.n == 0)
	{
		open_write = false;
		(void) collect();
		simple('V', 0);
	}
	flush();
}

/* the transaction, or a part of it, is undone: what Go says of the batch no longer matters */
static void
give_up_batch(void)
{
	batch.n = 0;
	open_write = for_index = false;
	if (!sent.out)
		return;
	sent.out = false;
	if (in_rpc)
		return;
	in_rpc = true;
	for (;;)
	{
		StringInfoData out;
		char		st;

		get();
		st = pq_getmsgbyte(&in);
		if (st == 'c')
		{
			frame(&out, 'e');
			put(&out);
			pfree(out.data);
		}
		else if (unread == 0)
			break;
		else
		{
			unread--;
			if (st != 'E' && in.cursor < in.len)
				commit_waits = pq_getmsgbyte(&in);	/* the answer to 'B' */
		}
	}
	in_rpc = false;
}

/* fail with the key that the Source has */
static void
refuse(void)
{
	Relation	r = table_open(checks.refused_rel, NoLock);
	Relation	idx = index_open(checks.by, AccessShareLock);
	TupleTableSlot *slot = table_slot_create(r, NULL);
	Datum		vals[INDEX_MAX_KEYS];
	bool		nulls[INDEX_MAX_KEYS];

	if (!heap->tuple_fetch_row_version(r, &checks.refused, SnapshotAny, slot))
		elog(ERROR, "the row that was refused is gone");
	for (int i = 0; i < IndexRelationGetNumberOfKeyAttributes(idx); i++)
		vals[i] = slot_getattr(slot, idx->rd_index->indkey.values[i], &nulls[i]);
	duplicate(r, idx, vals, nulls);
}

/* the refusal, if any, comes from "in" to checks instead of failing the statement */
static bool
flush_quietly(void)
{
	checks.by = InvalidOid;
	batch.quiet = true;
	PG_TRY();
	{
		flush_as(false);
	}
	PG_FINALLY();
	{
		batch.quiet = false;
	}
	PG_END_TRY();
	return OidIsValid(checks.by);
}

/* a new row PostgreSQL has just stored, and its keys, which Go looks up on the Source */
static void
batch_insert(Relation r, TupleTableSlot *slot, Terms *t)
{
	StringInfo	b;
	int			nkeys = 0;
	List	   *l = RelationGetIndexList(r);
	ListCell   *lc;
	Relation	idx[MAX_UNIQUE];

	checks.rel = InvalidOid;
	checks.n = checks.nmany = 0;
	b = batch_row(r);
	foreach(lc, l)
	{
		Relation	i = RelationIdGetRelation(lfirst_oid(lc));
		bool		told = false,
					anynull = false;

		if (nkeys == MAX_UNIQUE || !simple_unique(i))
		{
			RelationClose(i);
			continue;
		}
		for (int k = 0; k < batch.ntold; k++)
			told |= batch.told[k] == i->rd_id;
		if (!told)
		{
			if (batch.ntold == lengthof(batch.told))
			{
				RelationClose(i);
				continue;
			}
			batch.told[batch.ntold++] = i->rd_id;
			pq_sendbyte(b, 'x');
			pq_sendint32(b, i->rd_id);
			s_index(b, i);
			for (int k = 0; k < IndexRelationGetNumberOfKeyAttributes(i); k++)
				sstr(b, tyname(key_type(i, k)));
		}
		for (int k = 0; k < IndexRelationGetNumberOfKeyAttributes(i); k++)
			anynull |= slot_attisnull(slot, i->rd_index->indkey.values[k]);
		checks.idx[checks.n] = i->rd_id;
		checks.verdict[checks.n++] = V_FREE;	/* or the batch fails */
		if (anynull)
			RelationClose(i);
		else
			idx[nkeys++] = i;
	}
	list_free(l);
	pq_sendbyte(b, 'I');
	srow(b, r, slot);
	pq_sendbyte(b, nkeys);
	for (int i = 0; i < nkeys; i++)
	{
		pq_sendint32(b, idx[i]->rd_id);
		for (int k = 0; k < IndexRelationGetNumberOfKeyAttributes(idx[i]); k++)
		{
			bool		nu;
			Datum		v = slot_getattr(slot, idx[i]->rd_index->indkey.values[k], &nu);

			sstr(b, outtext(key_type(idx[i], k), v));
		}
		RelationClose(idx[i]);
	}
	checks.tid = slot->tts_tid;
	checks.rel = r->rd_id;
	batch_done(r, &slot->tts_tid, t);
}

/* the unique indexes whose key this update keeps need no look at the Source */
static void
keeps_keys(Relation r, ItemPointer tid)
{
	List	   *l = RelationGetIndexList(r);
	ListCell   *lc;

	checks.rel = InvalidOid;
	checks.n = checks.nmany = 0;
	foreach(lc, l)
	{
		Relation	i = RelationIdGetRelation(lfirst_oid(lc));

		if (checks.n < INDEX_MAX_KEYS && simple_unique(i))
		{
			checks.idx[checks.n] = i->rd_id;
			checks.verdict[checks.n++] = V_FREE;
		}
		RelationClose(i);
	}
	list_free(l);
	checks.tid = *tid;
	checks.rel = r->rd_id;
}

/* the identity of the Source row a stored row stands for, as Go writes it; NULL: none */
static char *
stored_identity(Relation r, TupleTableSlot *slot, Terms *t, int *len)
{
	StringInfoData k;

	*len = 0;
	if (t->nident == 0)
		return NULL;
	initStringInfo(&k);
	pq_sendbyte(&k, 'k');
	for (int i = 0; i < t->nident; i++)
	{
		bool		nu;
		Datum		v = slot_getattr(slot, t->ident[i] + 1, &nu);

		if (nu)
			return NULL;
		sstr(&k, outtext(TupleDescAttr(RelationGetDescr(r), t->ident[i])->atttypid, v));
	}
	*len = k.len;
	return k.data;
}

/* change a row now and put it in the batch; the row is locked, and so is its identity */
static void
batch_change(char op, Relation r, ItemPointer tid, bool src, TupleTableSlot *old, const char *k, int klen,
			 int strength, Terms *t)
{
	StringInfo	b;
	ItemPointerData at = *tid;

	store_change(op == 'U', src, &at, k, klen, strength);
	if (k)
		unlock_identity(k, klen, strength);
	b = batch_row(r);
	pq_sendbyte(b, op);
	pq_sendbyte(b, src);
	pq_sendint32(b, ItemPointerGetBlockNumberNoCheck(&at) & (src ? ~SRC_BIT : ~0));
	pq_sendint16(b, ItemPointerGetOffsetNumberNoCheck(&at));
	sbytes(b, k, klen);
	if (!src)
		srow(b, r, old);
	if (op == 'U')
	{
		srow(b, r, cur.slot);
		keeps_keys(r, &cur.slot->tts_tid);
	}
	batch_done(r, &at, t);
}

/* ---- writes ---- */
static void
do_insert(Relation r, TupleTableSlot *slot, CommandId cid, int opt, struct BulkInsertStateData *bi, bool spec, uint32 tok)
{
	StringInfoData b;

	rq_rel(&b, 'I', r);
	srow(&b, r, slot);
	if (spec)
	{
		checks.rel = InvalidOid;
		checks.n = checks.nmany = 0;
		pq_sendbyte(&b, 0);
	}
	else
		s_checks(&b, r, NULL, slot);
	pq_sendbyte(&b, spec);
	cur.slot = slot;
	cur.cid = cid;
	cur.options = opt;
	cur.bi = bi;
	cur.speculative = spec;
	cur.token = tok;
	rpc(&b);
	g_checks();
	rest();
	row_open();
	checks.tid = slot->tts_tid;
	checks.rel = r->rd_id;
}

static void
t_insert(Relation r, TupleTableSlot *slot, CommandId cid, int opt, struct BulkInsertStateData *bi)
{
	Terms	   *t;
	MemoryContext o;

	if (!is_vdb(r))
	{
		heap->tuple_insert(r, slot, cid, opt, bi);
		return;
	}
	o = scratch();
	if ((t = terms_of(r, 'I')) != NULL)
	{
		heap->tuple_insert(r, slot, cid, opt, bi);
		batch_insert(r, slot, t);
	}
	else
		do_insert(r, slot, cid, opt, bi, false, 0);
	MemoryContextSwitchTo(o);
}

static void
t_insspec(Relation r, TupleTableSlot *slot, CommandId cid, int opt, struct BulkInsertStateData *bi, uint32 tok)
{
	if (is_vdb(r))
		do_insert(r, slot, cid, opt, bi, true, tok);
	else
		heap->tuple_insert_speculative(r, slot, cid, opt, bi, tok);
}

static void
t_compspec(Relation r, TupleTableSlot *slot, uint32 tok, bool ok)
{
	StringInfoData b;

	heap->tuple_complete_speculative(r, slot, tok, ok);
	if (!ok && is_vdb(r))
	{
		open_write = false;		/* Go drops the insert it waits with */
		rq_rel(&b, 'K', r);
		rpc(&b);
	}
}

/* the rows of a COPY, stored already; their index entries come next */
static void
copied(Relation r, TupleTableSlot **s, int n, Terms *t)
{
	MemoryContext o;

	flush();
	checks.by = InvalidOid;
	batch.quiet = batch.copying = true;
	PG_TRY();
	{
		for (int i = 0; i < n && !OidIsValid(checks.by); i++)
		{
			o = scratch();
			batch_insert(r, s[i], t);
			MemoryContextSwitchTo(o);
		}
		if (!OidIsValid(checks.by))
			flush_as(false);
	}
	PG_FINALLY();
	{
		batch.quiet = batch.copying = false;
		batch.n = 0;
	}
	PG_END_TRY();
	if (checks.maxmany < n)
	{
		checks.maxmany = 0;
		if (checks.many)
			pfree(checks.many);
		checks.many = MemoryContextAlloc(TopMemoryContext, sizeof(ItemPointerData) * n);
		checks.maxmany = n;
	}
	for (int i = 0; i < n; i++)
		checks.many[i] = s[i]->tts_tid;
	checks.nmany = n;
	checks.at = 0;
}

static void
t_multi(Relation r, TupleTableSlot **s, int n, CommandId cid, int opt, struct BulkInsertStateData *bi)
{
	Terms	   *t;
	char		was = run.op;

	if (!is_vdb(r))
	{
		heap->multi_insert(r, s, n, cid, opt, bi);
		return;
	}
	run.op = 'I';				/* COPY brings many rows only where nothing runs in between */
	t = terms_of(r, 'I');
	run.op = was;
	if (t)
	{
		heap->multi_insert(r, s, n, cid, opt, bi);
		copied(r, s, n, t);
		return;
	}
	for (int i = 0; i < n; i++)
		do_insert(r, s[i], cid, opt, bi, false, 0);
}

/* does the new row change a column of a unique key? (heap_update's own test) */
static bool
key_changes(Relation r, TupleTableSlot *old, TupleTableSlot *new)
{
	Bitmapset  *k = RelationGetIndexAttrBitmap(r, INDEX_ATTR_BITMAP_KEY);
	int			i = -1;

	while ((i = bms_next_member(k, i)) >= 0)
	{
		AttrNumber	a = i + FirstLowInvalidHeapAttributeNumber;
		bool		n1,
					n2;
		Datum		x,
					y;
		CompactAttribute *c;

		if (a <= 0)
			return true;
		x = slot_getattr(old, a, &n1);
		y = slot_getattr(new, a, &n2);
		c = TupleDescCompactAttr(RelationGetDescr(r), a - 1);
		if (n1 != n2 || (!n1 && !datumIsEqual(x, y, c->attbyval, c->attlen)))
			return true;
	}
	return false;
}

/*
 * Turn Go's answer about a Source row that somebody changed first into
 * PostgreSQL's own result, then let the executor do what it does for any row.
 */
static TM_Result
src_changed(ItemPointer tid, CommandId cid, TM_FailureData *f, bool *self)
{
	int			st = pq_getmsgbyte(&in);

	f->xmax = pq_getmsgint(&in, 4);
	gtid(&f->ctid);
	f->cmax = pq_getmsgint(&in, 4);
	f->traversed = false;
	*self = st == T_SELF;
	if (st == T_SELF && f->cmax >= cid)
		return TM_SelfModified;
	if (st != T_SELF)
		f->cmax = InvalidCommandId;
	if (ItemPointerGetOffsetNumberNoCheck(&f->ctid) == 0)
	{
		f->ctid = *tid;
		return TM_Deleted;
	}
	return TM_Updated;
}

static TM_Result
modify_row(char op, Relation r, ItemPointer tid, TupleTableSlot *slot, CommandId cid, Snapshot s, Snapshot cc,
	   TM_FailureData *f, LockTupleMode *lm, TU_UpdateIndexes *ui, bool moved)
{
	StringInfoData b;
	bool		src = is_src(tid),
				self;
	TupleTableSlot *old = NULL;
	SrcRow	   *row = src ? remembered(r, tid) : NULL;
	int			strength = 3;
	bool		keeps = true,	/* the unique keys */
				locked = false,
				batched;
	Terms	   *t = moved ? NULL : terms_of(r, op);
	StringInfoData touch;
	TState		state = T_NONE;
	char	   *k = NULL;
	int			klen = 0;

	if (row && row->part && op != 'D')
		row = NULL;				/* an UPDATE of another plan of this statement */
	if (!src || row)
	{
		old = table_slot_create(r, NULL);
		if (src)
			store_src(row->t, old);
		else if (!heap->tuple_fetch_row_version(r, tid, SnapshotAny, old))
			elog(ERROR, "the row to change is gone");
		keeps = op == 'D' || !key_changes(r, old, slot);
		if (op == 'U' && keeps)
			strength = src ? row->strength : 2;
	}
	cur.slot = slot;
	cur.cid = cid;
	cur.snap = s;
	cur.crosscheck = cc;
	cur.f = f;
	cur.lm = lm;
	cur.ui = ui;
	cur.moved = moved;
	cur.res = TM_Ok;
	f->traversed = false;

	/* lock the row first, and say what came of it: Go decides with that */
	if (!t)
		flush();				/* a row that goes by itself comes after those of the batch */
	cur.rel = r;
	if (!src)
		locked = lock_stored(tid, strength, LockWaitBlock);
	else if (row && row->strength != ASK)
	{
		locked = lock_identity(row->key, row->klen, strength, false);
		/* the row goes with the batch if it has no entry, and then nobody needs to know more */
		if (!(locked && t && keeps && run.on && standing.rel == r->rd_id && standing_holds() &&
			  standing.cid == GetCurrentCommandId(false) && entries_lack(r, row->key, row->klen)))
		{
			initStringInfo(&touch);
			state = s_touch(&touch, row->key, row->klen, true, run.on);
		}
	}
	batched = t && keeps && locked && state == T_NONE;
	if (batched)
	{
		if (src)
			k = row->key, klen = row->klen;
		else if ((k = stored_identity(r, old, t, &klen)) != NULL)
			(void) lock_identity(k, klen, strength, false);
		batch_change(op, r, tid, src, old, k, klen, strength, t);
		ExecDropSingleTupleTableSlot(old);
		return TM_Ok;
	}
	rq_rel(&b, op, r);
	pq_sendbyte(&b, src);
	pq_sendint32(&b, ItemPointerGetBlockNumberNoCheck(tid) & (src ? ~SRC_BIT : ~0));
	pq_sendint16(&b, ItemPointerGetOffsetNumberNoCheck(tid));
	pq_sendbyte(&b, strength);
	pq_sendbyte(&b, locked);
	if (!src)
		srow(&b, r, old);
	else if (locked)
		appendBinaryStringInfo(&b, touch.data, touch.len);
	if (op == 'U')
	{
		srow(&b, r, slot);
		s_checks(&b, r, old, slot);
	}
	if (old)
		ExecDropSingleTupleTableSlot(old);
	rpc(&b);
	switch (pq_getmsgbyte(&in))
	{
		case 0:
			if (op == 'U')
				g_checks();
			rest();
			row_open();
			if (op == 'U')
			{
				checks.tid = slot->tts_tid;
				checks.rel = r->rd_id;
			}
			return TM_Ok;
		case 1:					/* a stored row: PostgreSQL said why itself */
			if (lm)
				*lm = tup_mode[strength];
			return cur.res;
		default:
			if (lm)
				*lm = LockTupleNoKeyExclusive;
			return src_changed(tid, cid, f, &self);
	}
}

static TM_Result
modify(char op, Relation r, ItemPointer tid, TupleTableSlot *slot, CommandId cid, Snapshot s, Snapshot cc,
	   TM_FailureData *f, LockTupleMode *lm, TU_UpdateIndexes *ui, bool moved)
{
	MemoryContext o = scratch();
	TM_Result	res = modify_row(op, r, tid, slot, cid, s, cc, f, lm, ui, moved);

	MemoryContextSwitchTo(o);
	return res;
}

static TM_Result
t_delete(Relation r, ItemPointer tid, CommandId cid, Snapshot s, Snapshot cc, bool wait, TM_FailureData *f, bool cp)
{
	return is_vdb(r) ? modify('D', r, tid, NULL, cid, s, cc, f, NULL, NULL, cp)
		: heap->tuple_delete(r, tid, cid, s, cc, wait, f, cp);
}

static TM_Result
t_update(Relation r, ItemPointer tid, TupleTableSlot *slot, CommandId cid, Snapshot s, Snapshot cc, bool wait,
		 TM_FailureData *f, LockTupleMode *lm, TU_UpdateIndexes *ui)
{
	if (!is_vdb(r))
		return heap->tuple_update(r, tid, slot, cid, s, cc, wait, f, lm, ui);
	*ui = TU_None;
	slot->tts_tableOid = r->rd_id;
	return modify('U', r, tid, slot, cid, s, cc, f, lm, ui, false);
}

/*
 * This command changed the row after somebody else's change did. heap reports
 * the command that made the newest version, because it starts at the version
 * that the Source row stands for here; heap_lock_tuple was not given that one.
 */
static TM_Result
last_by_self(Relation r, ItemPointer tid, TM_FailureData *f)
{
	for (;;)
	{
		HeapTupleData t;
		Buffer		buf;
		bool		last;

		t.t_self = *tid;
		if (!heap_fetch(r, SnapshotAny, &t, &buf, false))
			return TM_Deleted;
		last = (t.t_data->t_infomask & HEAP_XMAX_INVALID) || HEAP_XMAX_IS_LOCKED_ONLY(t.t_data->t_infomask);
		if (last)
			f->cmax = HeapTupleHeaderGetCmin(t.t_data);
		*tid = t.t_data->t_ctid;
		ReleaseBuffer(buf);
		if (last)
			return TM_SelfModified;
		if (ItemPointerEquals(tid, &t.t_self) || ItemPointerIndicatesMovedPartitions(tid))
			return TM_Deleted;
	}
}

static TM_Result
t_lock(Relation r, ItemPointer tid, Snapshot s, TupleTableSlot *slot, CommandId cid, LockTupleMode m,
	   LockWaitPolicy p, uint8 flags, TM_FailureData *f)
{
	StringInfoData b;
	SrcRow		row;
	TM_Result	res;
	bool		self;

	if (!is_src(tid) || !is_vdb(r))
		return heap->tuple_lock(r, tid, s, slot, cid, m, p, flags, f);
	rq_rel(&b, 'L', r);
	pq_sendint32(&b, ItemPointerGetBlockNumberNoCheck(tid) & ~SRC_BIT);
	pq_sendint16(&b, ItemPointerGetOffsetNumberNoCheck(tid));
	pq_sendbyte(&b, (int) m);
	pq_sendbyte(&b, (int) p);
	cur.cid = cid;
	cur.snap = s;
	cur.ndirty = 0;
	f->traversed = false;
	rpc(&b);
	switch (pq_getmsgbyte(&in))
	{
		case 0:
			gsrc(r, &row);
			store_src(row.t, slot);
			slot->tts_tableOid = r->rd_id;
			return TM_Ok;
		case 1:
			if (p == LockWaitError)
				ereport(ERROR, (errcode(ERRCODE_LOCK_NOT_AVAILABLE),
								errmsg("could not obtain lock on row in relation \"%s\"", RelationGetRelationName(r))));
			return TM_WouldBlock;
	}
	res = src_changed(tid, cid, f, &self);
	if (res == TM_Updated && (flags & TUPLE_LOCK_FLAG_FIND_LAST_VERSION))
	{
		if (ItemPointerIndicatesMovedPartitions(&f->ctid))
			ereport(ERROR, (errcode(ERRCODE_T_R_SERIALIZATION_FAILURE),
							errmsg("tuple to be locked was already moved to another partition due to concurrent update")));
		*tid = f->ctid;
		res = heap->tuple_lock(r, tid, s, slot, cid, m, p, flags, f);
		if (res == TM_SelfModified)
			res = last_by_self(r, tid, f);
		f->traversed = true;
	}
	return res;
}

/* TRUNCATE gives an existing table new storage; CREATE TABLE and rewrites use a new pg_class row */
static void
truncated(Relation r)
{
	StringInfoData b;

	if (!is_vdb(r) || !IsNormalProcessingMode() || !SearchSysCacheExists1(RELOID, ObjectIdGetDatum(r->rd_id)))
		return;
	rq_rel(&b, 'T', r);
	rpc(&b);
}

static void
t_newfile(Relation r, const RelFileLocator *n, char p, TransactionId *fx, MultiXactId *mm)
{
	heap->relation_set_new_filelocator(r, n, p, fx, mm);
	truncated(r);
}

static void
t_trunc(Relation r)
{
	heap->relation_nontransactional_truncate(r);
	truncated(r);
}

/* heap's own code for these opens scans and reads them as heap scans */
#define AS_HEAP(r, call) \
	do { const TableAmRoutine *am_ = (r)->rd_tableam; (r)->rd_tableam = heap; \
		PG_TRY(); { call; } PG_FINALLY(); { (r)->rd_tableam = am_; } PG_END_TRY(); } while (0)

static double
t_build(Relation r, Relation idx, struct IndexInfo *ii, bool sync, bool anyvis, bool prog, BlockNumber st,
		BlockNumber n, IndexBuildCallback cb, void *cbs, TableScanDesc scan)
{
	volatile double k = 0;

	AS_HEAP(r, k = heap->index_build_range_scan(r, idx, ii, sync, anyvis, prog, st, n, cb, cbs, scan));
	return k;
}

static void
t_validate(Relation r, Relation idx, struct IndexInfo *ii, Snapshot s, struct ValidateIndexState *v)
{
	AS_HEAP(r, heap->index_validate_scan(r, idx, ii, s, v));
}

static void
t_cluster(Relation o, Relation n, Relation idx, bool us, TransactionId ox, TransactionId *fx, MultiXactId *mc,
		  double *a, double *b, double *c)
{
	AS_HEAP(o, heap->relation_copy_for_cluster(o, n, idx, us, ox, fx, mc, a, b, c));
}

/* how many rows fit on a page, worked out from the columns as PostgreSQL does it */
static double
page_rows(Relation r)
{
	double		wide = get_rel_data_width(r, NULL) + MAXALIGN(SizeofHeapTupleHeader) + sizeof(ItemIdData);

	return Max(1, floor((BLCKSZ - SizeOfPageHeaderData) / wide));
}

/*
 * About how many rows VDB stores itself. Not from pg_class, as PostgreSQL does
 * it: those numbers are the Source's, or 0 after an ANALYZE without a sample.
 */
static double
own_rows(Relation r)
{
	return RelationGetNumberOfBlocks(r) * page_rows(r);
}

/*
 * How large the Source's table is, for the planner; nothing after a TRUNCATE.
 * guess: the Source has no statistics for it, so the rows are PostgreSQL's guess.
 */
static bool
src_size(Relation r, double *rows, double *pages, bool *guess)
{
	int			at = r->rd_id % NDESC;
	StringInfoData b;

	if (!is_vdb(r) || !mirrored(r))
		return false;
	if (all_gone(r))
		return false;
	if (est[at].oid != r->rd_id || desc_stale)
	{
		rq_rel(&b, 'N', r);
		rpc(&b);
		est[at].rows = (uint32) pq_getmsgint(&in, 4);
		est[at].pages = (uint32) pq_getmsgint(&in, 4);
		est[at].oid = desc_stale ? InvalidOid : r->rd_id;
	}
	*pages = est[at].pages;
	*guess = est[at].rows == PG_UINT32_MAX;
	*rows = *guess ? *pages * page_rows(r) : est[at].rows;
	return true;
}

static void
t_est(Relation r, int32 *w, BlockNumber *pages, double *tuples, double *vis)
{
	double		n,
				p;
	bool		guess;

	heap->relation_estimate_size(r, w, pages, tuples, vis);
	if (!src_size(r, &n, &p, &guess))
		return;
	n += own_rows(r);
	p += RelationGetNumberOfBlocks(r);
	if (guess && p < 10)
	{
		/* PostgreSQL takes a table without statistics for one that will grow */
		p = 10;
		n = p * page_rows(r);
	}
	*tuples = n;
	*pages = p;
	*vis = 0;
}

/*
 * ANALYZE sees only the rows VDB stores. While the Source's part of the table
 * is the larger one, its statistics, copied with the schema, describe the table
 * better: with no row in the sample, PostgreSQL leaves the columns' alone.
 */
static bool
t_analyze(TableScanDesc s, ReadStream *stream)
{
	double		n,
				p;
	bool		guess;

	if (src_size(s->rs_rd, &n, &p, &guess) && n >= own_rows(s->rs_rd))
		return false;
	return heap->scan_analyze_next_block(s, stream);
}

/* ---- transactions ---- */
static void
xact_go(XactEvent e)
{
	if (e == XACT_EVENT_COMMIT || e == XACT_EVENT_ABORT)
	{
		nsub = 0;
		sieve_drop();
		entries_drop();
	}
	if (e == XACT_EVENT_ABORT)
		give_up_batch();
	if (e == XACT_EVENT_COMMIT || e == XACT_EVENT_ABORT)
		ddl_forget();
	else if (e == XACT_EVENT_PRE_COMMIT && (redefined || dropped))
		ddl_say();
	if (!touched_xact)
		return;
	if (e == XACT_EVENT_PRE_COMMIT)
	{
		flush();
		/* find a serialization failure before the commit pipeline runs, not after */
		PreCommit_CheckForSerializationFailure();
		if (TransactionIdIsValid(GetTopTransactionIdIfAny()) || commit_waits || unread > 0)
			simple('C', 0);
		else
			post_simple('C');	/* it only read */
	}
	else if (e == XACT_EVENT_PRE_PREPARE && max_prepared_xacts > 0)	/* else PostgreSQL refuses it itself */
		ereport(ERROR, (errcode(ERRCODE_FEATURE_NOT_SUPPORTED), errmsg("VDB does not support PREPARE TRANSACTION")));
	else if (e == XACT_EVENT_COMMIT || e == XACT_EVENT_ABORT)
	{
		/*
		 * Go is still in its commit pipeline, at the point where the changes
		 * become visible. PostgreSQL has made them so by now, or has dropped
		 * them. Go raises vdb.transaction.committed after a 'Z' and never else.
		 */
		touched_xact = false;
		if (!in_rpc)
		{
			if (e == XACT_EVENT_ABORT)
				simple('A', 0);
			else
				post_simple('Z');
		}
	}
}

static void said_done(void);

static void
xact_cb(XactEvent e, void *a)
{
	xact_go(e);
	if (e == XACT_EVENT_COMMIT || e == XACT_EVENT_ABORT)
		said_done();
}

/* is there a scan of a table whose rows the statement changes or locks? */
static bool
scans_target(PlanState *s, void *p)
{
	PlannedStmt *stmt = p;
	Index		rti = 0;
	ListCell   *lc;

	switch (nodeTag(s))
	{
		case T_SeqScanState:
		case T_SampleScanState:
		case T_IndexScanState:
		case T_IndexOnlyScanState:
		case T_BitmapHeapScanState:
		case T_TidScanState:
		case T_TidRangeScanState:
			rti = ((Scan *) s->plan)->scanrelid;
			break;
		default:
			break;
	}
	if (rti > 0)
	{
		if (list_member_int(stmt->resultRelations, rti))
			return true;
		foreach(lc, stmt->rowMarks)
			if (lfirst_node(PlanRowMark, lc)->rti == rti)
				return true;
	}
	return planstate_tree_walker(s, scans_target, p);
}

/* do rows it changes or locks wait in memory or on disk until all are read? */
static bool
waits_in(PlanState *s, void *p)
{
	switch (nodeTag(s))
	{
		case T_HashState:
		case T_SortState:
		case T_IncrementalSortState:
		case T_MaterialState:
		case T_MemoizeState:
		case T_AggState:
		case T_WindowAggState:
		case T_CteScanState:
		case T_RecursiveUnionState:
			if (scans_target(s, p))
				return true;
			break;
		default:
			break;
	}
	return planstate_tree_walker(s, waits_in, p);
}

static bool
waits(PlanState *s, PlannedStmt *p)
{
	return s && waits_in(s, p);
}

/*
 * ---- reading ahead ----
 * PostgreSQL asks for one row at a time, and each would cost a message and a
 * query on the Source. So the rows that drive the asking are read ahead:
 *
 * - The outer rows of a nested loop. The keys that its inner index scan will
 *   look up are asked for together, as one ordered read of the Source. When the
 *   scan comes to a key, the Source's rows for it are here already.
 * - The rows of an UPDATE or DELETE that waited in a sort or a hash table. The
 *   old rows they name are asked for together.
 *
 * Only the node below hands out its rows from a buffer; the plan stays as it
 * is. Reading ahead must not be noticed, so there are no volatile functions
 * below, and the first row comes alone: a LIMIT may need no more.
 */
#define AHEAD 1000				/* rows read ahead */
#define AHEAD_FOUND 20000		/* the Source's rows for them, about */

typedef struct
{
	Datum		v[INDEX_MAX_KEYS];
	int			first,			/* its rows in Ahead.p */
				n;
	bool		answered;
}			AheadKey;

typedef struct
{
	dlist_node	node;
	MemoryContextCallback cb;
	PlanState  *ps;				/* the node that is read ahead */
	ExecProcNodeMtd real;
	const TupleTableSlotOps *ops;
	TupleTableSlot *slot[AHEAD];
	int			n,
				at,
				want,
				most;
	bool		done;
	/* a nested loop */
	NestLoopState *nl;
	PlanState  *scan;			/* its inner index scan */
	Relation	rel,
				idx;
	ScanKey		keys;
	int			nall,			/* scan keys */
				nkeys;			/* index columns that are looked up; the other scan keys are fixed */
	IndexRuntimeKeyInfo *rt;
	int			nrt;
	ExprContext *ec;
	FmgrInfo	rowcmp[INDEX_MAX_KEYS],
				keycmp[INDEX_MAX_KEYS];
	Oid			type[INDEX_MAX_KEYS];
	int			col[INDEX_MAX_KEYS];	/* by index column: its scan key */
	Snapshot	snap;
	MemoryContext cxt,			/* for one batch */
				page;
	AheadKey   *key;
	int			nkey;
	Pages		p;
	/* or an UPDATE or DELETE */
	ResultRelInfo *target;
}			Ahead;
static dlist_head aheads = DLIST_STATIC_INIT(aheads);
static ExecutorStart_hook_type prev_start;

static int
ahead_cmp(Ahead *a, FmgrInfo *f, Datum *x, Datum *y)
{
	for (int i = 0; i < a->nkeys; i++)
	{
		int			c = DatumGetInt32(FunctionCall2Coll(&f[i], a->idx->rd_indcollation[i], x[i], y[i]));

		if (c)
			return (a->idx->rd_indoption[i] & INDOPTION_DESC) ? -c : c;
	}
	return 0;
}

static int
ahead_sort(const void *x, const void *y, void *a)
{
	return ahead_cmp(a, ((Ahead *) a)->keycmp, ((AheadKey *) x)->v, ((AheadKey *) y)->v);
}

/* is scan key i one of those looked up? */
static bool
ahead_looks_up(Ahead *a, int i)
{
	int			c = a->keys[i].sk_attno - 1;

	return c < a->nkeys && a->col[c] == i;
}

/* the values of index column i as an array */
static char *
ahead_array(Ahead *a, int i)
{
	Datum	   *v = palloc(sizeof(Datum) * a->nkey);
	int16		len;
	bool		byval;
	char		align;

	for (int k = 0; k < a->nkey; k++)
		v[k] = a->key[k].v[i];
	get_typlenbyvalalign(a->type[i], &len, &byval, &align);
	return outtext(get_array_type(a->type[i]), PointerGetDatum(construct_array(v, a->nkey, a->type[i], len, byval, align)));
}

/* ask for the keys that the buffered outer rows lead to */
static void
ahead_keys(Ahead *a)
{
	ExprContext *ec = a->ec;
	MemoryContext o;
	StringInfoData b;
	NestLoop   *nl = (NestLoop *) a->nl->js.ps.plan;
	int			nvary = 0,
				vary = 0,
				k = 0,
				sent = 0;
	bool		varies[INDEX_MAX_KEYS] = {0};
	Wish	   *was = wish;

	pages_end(&a->p);
	MemoryContextReset(a->page);
	MemoryContextReset(a->cxt);
	a->p.src = NULL;
	a->nkey = 0;
	o = MemoryContextSwitchTo(a->cxt);
	a->key = palloc(sizeof(AheadKey) * a->n);
	for (int i = 0; i < a->n; i++)
	{
		AheadKey   *key = &a->key[a->nkey];
		bool		null = false;
		ListCell   *lc;

		foreach(lc, nl->nestParams)
		{
			NestLoopParam *p = lfirst(lc);
			ParamExecData *x = &ec->ecxt_param_exec_vals[p->paramno];

			x->value = slot_getattr(a->slot[i], p->paramval->varattno, &x->isnull);
		}
		ResetExprContext(ec);
		ExecIndexEvalRuntimeKeys(ec, a->rt, a->nrt);
		for (int c = 0; c < a->nkeys && !null; c++)
		{
			ScanKey		s = &a->keys[a->col[c]];
			int16		len;
			bool		byval;

			null = (s->sk_flags & SK_ISNULL) != 0;
			get_typlenbyval(a->type[c], &len, &byval);
			if (!null)
				key->v[c] = datumCopy(s->sk_argument, byval, len);
		}
		key->n = key->first = 0;
		key->answered = false;
		if (!null)
			a->nkey++;
	}
	if (a->nkey == 0)
	{
		MemoryContextSwitchTo(o);
		return;
	}
	qsort_arg(a->key, a->nkey, sizeof(AheadKey), ahead_sort, a);
	for (int i = 1; i < a->nkey; i++)
		if (ahead_cmp(a, a->keycmp, a->key[k].v, a->key[i].v) != 0)
			a->key[++k] = a->key[i];
	a->nkey = k + 1;
	for (int c = 0; c < a->nkeys; c++)
	{
		for (int i = 1; i < a->nkey && !varies[c]; i++)
			varies[c] = FunctionCall2Coll(&a->keycmp[c], a->idx->rd_indcollation[c], a->key[0].v[c], a->key[i].v[c]) != 0;
		nvary += varies[c];
		vary = varies[c] ? c : vary;
	}

	/* one ordered read of the Source; what varies is a list */
	wish = wish_of(a->scan);	/* the inner side is what this is for */
	s_scan(&b, a->rel, a->snap, a->idx->rd_index->indisunique && a->nkeys == IndexRelationGetNumberOfKeyAttributes(a->idx));
	wish = was;
	pq_sendbyte(&b, 1);
	s_index(&b, a->idx);
	pq_sendbyte(&b, false);
	pq_sendint32(&b, a->nall - nvary + (nvary > 0));
	for (int i = 0; i < a->nall; i++)
		if (!ahead_looks_up(a, i))
		{
			ScanKey		k = &a->keys[i];
			Oid			ty = OidIsValid(k->sk_subtype) ? k->sk_subtype : a->idx->rd_opcintype[k->sk_attno - 1];

			pq_sendint16(&b, k->sk_attno - 1);
			pq_sendbyte(&b, 'o');
			pq_sendbyte(&b, k->sk_strategy);
			sstr(&b, outtext(ty, k->sk_argument));
			sstr(&b, tyname(ty));
		}
	for (int c = 0; c < a->nkeys; c++)
		if (!varies[c])
		{
			pq_sendint16(&b, c);
			pq_sendbyte(&b, 'o');
			pq_sendbyte(&b, BTEqualStrategyNumber);
			sstr(&b, outtext(a->type[c], a->key[0].v[c]));
			sstr(&b, tyname(a->type[c]));
		}
	if (nvary == 1)
	{
		pq_sendint16(&b, vary);
		pq_sendbyte(&b, 'a');
		pq_sendbyte(&b, BTEqualStrategyNumber);
		sstr(&b, ahead_array(a, vary));
		sstr(&b, tyname(get_array_type(a->type[vary])));
	}
	else if (nvary > 1)
	{
		pq_sendint16(&b, vary);
		pq_sendbyte(&b, 't');
		pq_sendbyte(&b, nvary);
		for (int c = 0; c < a->nkeys; c++)
			if (varies[c])
			{
				pq_sendint16(&b, c);
				sstr(&b, ahead_array(a, c));
				sstr(&b, tyname(get_array_type(a->type[c])));
			}
	}
	pages_open(&a->p, &b, a->rel, a->snap, a->cxt, a->page);
	while (a->p.id != 0 && a->p.n < AHEAD_FOUND)
		pages_next(&a->p, true);

	/* both sides are in the order of the index */
	k = 0;
	for (int i = 0; i < a->p.n; i++)
	{
		Datum		v[INDEX_MAX_KEYS];
		int			c = 1;

		for (int j = 0; j < a->nkeys; j++)
		{
			bool		null;

			v[j] = heap_getattr(a->p.src[i].t, a->idx->rd_index->indkey.values[j], RelationGetDescr(a->rel), &null);
			if (null)
				elog(ERROR, "the Source sent a row nobody asked for");
		}
		while (k < a->nkey && (c = ahead_cmp(a, a->rowcmp, v, a->key[k].v)) > 0)
			k++;
		if (k == a->nkey || c != 0)
			elog(ERROR, "the Source's rows are not in the order of index \"%s\"", RelationGetRelationName(a->idx));
		if (a->key[k].n++ == 0)
			a->key[k].first = i;
	}
	/* if there is more, the last key may not have all its rows */
	sent = a->p.id != 0 ? k : a->nkey;
	for (int i = 0; i < sent; i++)
		a->key[i].answered = true;
	if (sent < a->nkey)
		a->most = Max(1, (int) ((int64) a->n * sent / a->nkey));
	pages_end(&a->p);
	MemoryContextSwitchTo(o);
}

/* is this the scan it was made for? */
static bool
ahead_same(Ahead *a, ScanKey keys)
{
	for (int i = 0; i < a->nall; i++)
		if (keys[i].sk_attno != a->keys[i].sk_attno || keys[i].sk_flags != 0 || keys[i].sk_strategy != a->keys[i].sk_strategy ||
			keys[i].sk_subtype != a->keys[i].sk_subtype ||
			(!ahead_looks_up(a, i) && keys[i].sk_argument != a->keys[i].sk_argument))
			return false;
	return true;
}

/* the Source's rows for a lookup, if they were asked for ahead */
static bool
ahead_answers(IndexScanDesc s, ScanDirection dir, Pages *p)
{
	dlist_iter	i;

	dlist_foreach(i, &aheads)
	{
		Ahead	   *a = dlist_container(Ahead, node, i.cur);
		Datum		v[INDEX_MAX_KEYS];
		int			lo = 0,
					hi = a->nkey;

		if (!a->nl || a->idx != s->indexRelation || a->snap != s->xs_snapshot || a->nall != s->numberOfKeys ||
			a->nkey == 0 || !ScanDirectionIsForward(dir) || !ahead_same(a, s->keyData))
			continue;
		for (int c = 0; c < a->nkeys; c++)
			v[c] = s->keyData[a->col[c]].sk_argument;
		while (lo < hi)
		{
			int			mid = (lo + hi) / 2,
						c = ahead_cmp(a, a->keycmp, v, a->key[mid].v);

			if (c == 0)
			{
				if (!a->key[mid].answered)
					return false;
				p->rel = a->rel;
				p->snap = a->snap;
				p->src = a->p.src + a->key[mid].first;
				p->n = a->key[mid].n;
				p->at = 0;
				p->id = 0;
				return true;
			}
			if (c < 0)
				hi = mid;
			else
				lo = mid + 1;
		}
	}
	return false;
}

/* read the old rows that the buffered rows name */
static void
ahead_rows(Ahead *a)
{
	Relation	r = a->target->ri_RelationDesc;
	StringInfoData b,
				t;
	int			n = 0;
	MemoryContext o;

	MemoryContextReset(a->cxt);
	o = MemoryContextSwitchTo(a->cxt);
	initStringInfo(&t);
	for (int i = 0; i < a->n; i++)
	{
		bool		null;
		ItemPointer tid = (ItemPointer) DatumGetPointer(slot_getattr(a->slot[i], a->target->ri_RowIdAttNo, &null));
		SrcRow	   *g;

		if (null || !is_src(tid) || ((g = remembered(r, tid)) != NULL && !g->part))
			continue;
		pq_sendint32(&t, ItemPointerGetBlockNumberNoCheck(tid) & ~SRC_BIT);
		pq_sendint16(&t, ItemPointerGetOffsetNumberNoCheck(tid));
		n++;
	}
	if (n > 0)
	{
		rq_rel(&b, 'R', r);
		pq_sendint32(&b, n);
		appendBinaryStringInfo(&b, t.data, t.len);
		cur.snap = a->snap;
		cur.ndirty = 0;
		rpc(&b);
		n = pq_getmsgint(&in, 4);
		for (int i = 0; i < n; i++)
		{
			SrcRow		row;

			gsrc(r, &row);
			remember(r, &row);
		}
	}
	MemoryContextSwitchTo(o);
}

static TupleTableSlot *
ahead_next(PlanState *ps)
{
	Ahead	   *a = NULL;
	dlist_iter	i;

	dlist_foreach(i, &aheads)
	{
		a = dlist_container(Ahead, node, i.cur);
		if (a->ps == ps)
			break;
	}
	Assert(a && a->ps == ps);
	if (a->at == a->n && !a->done)
	{
		a->at = a->n = 0;
		while (a->n < a->want)
		{
			TupleTableSlot *s = a->real(ps),
					   *t;

			if (TupIsNull(s))
			{
				a->done = true;
				break;
			}
			if (!a->slot[a->n])
			{
				MemoryContext o = MemoryContextSwitchTo(ps->state->es_query_cxt);

				a->slot[a->n] = MakeSingleTupleTableSlot(ExecGetResultType(ps), a->ops);
				MemoryContextSwitchTo(o);
			}
			t = a->slot[a->n++];
			ExecCopySlot(t, s);
			ExecMaterializeSlot(t);
			t->tts_tableOid = s->tts_tableOid;
		}
		a->want = Min(a->want * 8, a->most);
		a->nkey = 0;
		if (a->target && a->n > 0)
			ahead_rows(a);
		else if (a->n > 1)
			ahead_keys(a);
		a->want = Min(a->want, a->most);
	}
	return a->at < a->n ? a->slot[a->at++] : NULL;
}

static void
wish_gone(void *arg)
{
	if (wish == arg)
		wish = NULL;
	dlist_delete(&((Wish *) arg)->node);
}

static void
ahead_gone(void *arg)
{
	dlist_delete(&((Ahead *) arg)->node);
}

static Ahead *
ahead_new(PlanState *ps)
{
	EState	   *es = ps->state;
	MemoryContext o = MemoryContextSwitchTo(es->es_query_cxt);
	Ahead	   *a = palloc0(sizeof(Ahead));
	bool		fixed;

	a->ps = ps;
	a->ops = ExecGetResultSlotOps(ps, &fixed);
	if (!fixed)
		a->ops = &TTSOpsVirtual;
	a->want = 1;
	a->most = AHEAD;
	a->snap = es->es_snapshot;
	a->cxt = AllocSetContextCreate(es->es_query_cxt, "vdb read ahead", ALLOCSET_DEFAULT_SIZES);
	a->page = AllocSetContextCreate(es->es_query_cxt, "vdb Source rows", ALLOCSET_DEFAULT_SIZES);
	dlist_push_head(&aheads, &a->node);
	a->cb.func = ahead_gone;
	a->cb.arg = a;
	MemoryContextRegisterResetCallback(es->es_query_cxt, &a->cb);
	a->real = ps->ExecProcNodeReal;
	ExecSetExecProcNode(ps, ahead_next);
	MemoryContextSwitchTo(o);
	return a;
}

static bool
other_param(Node *n, void *nl)
{
	if (n == NULL)
		return false;
	if (IsA(n, Param) && ((Param *) n)->paramkind == PARAM_EXEC)
	{
		ListCell   *lc;

		foreach(lc, ((NestLoop *) nl)->nestParams)
			if (((NestLoopParam *) lfirst(lc))->paramno == ((Param *) n)->paramid)
				return false;
		return true;
	}
	return IsA(n, SubPlan) || expression_tree_walker(n, other_param, nl);
}

/* read a nested loop's outer side ahead if its inner side looks up keys of a mirrored table */
static void
ahead_loop(NestLoopState *nl)
{
	PlanState  *inner = innerPlanState(nl);
	Relation	rel,
				idx;
	ScanKey		keys;
	int			nkeys,
				nall,
				nrt;
	IndexRuntimeKeyInfo *rt;
	Ahead	   *a;
	MemoryContext o;
	int			col[INDEX_MAX_KEYS];

	if (IsA(inner, MemoizeState))
		inner = outerPlanState(inner);
	if (IsA(inner, IndexScanState))
	{
		IndexScanState *s = (IndexScanState *) inner;

		if (s->iss_NumOrderByKeys > 0 || !ScanDirectionIsForward(((IndexScan *) inner->plan)->indexorderdir))
			return;
		idx = s->iss_RelationDesc;
		keys = s->iss_ScanKeys;
		nkeys = s->iss_NumScanKeys;
		rt = s->iss_RuntimeKeys;
		nrt = s->iss_NumRuntimeKeys;
	}
	else if (IsA(inner, IndexOnlyScanState))
	{
		IndexOnlyScanState *s = (IndexOnlyScanState *) inner;

		if (s->ioss_NumOrderByKeys > 0 || !ScanDirectionIsForward(((IndexOnlyScan *) inner->plan)->indexorderdir))
			return;
		idx = s->ioss_RelationDesc;
		keys = s->ioss_ScanKeys;
		nkeys = s->ioss_NumScanKeys;
		rt = s->ioss_RuntimeKeys;
		nrt = s->ioss_NumRuntimeKeys;
	}
	else
		return;
	rel = ((ScanState *) inner)->ss_currentRelation;
	if (nrt == 0 || !idx || idx->rd_rel->relam != BTREE_AM_OID || !is_vdb(rel) || !mirrored(rel) ||
		!heap_attisnull(idx->rd_indextuple, Anum_pg_index_indpred, NULL))
		return;
	for (int i = 0; i < nrt; i++)
		if (other_param((Node *) rt[i].key_expr->expr, nl->js.ps.plan))
			return;
	/* the index's first columns must equal something; other conditions must be the same for every lookup */
	memset(col, -1, sizeof(col));
	nall = nkeys;
	for (int i = 0; i < nall; i++)
	{
		ScanKey		k = &keys[i];

		if ((k->sk_flags & ~SK_ISNULL) != 0)
			return;
		if (k->sk_strategy == BTEqualStrategyNumber && col[k->sk_attno - 1] < 0)
			col[k->sk_attno - 1] = i;
		else if (k->sk_flags != 0)
			return;
	}
	for (nkeys = 0; nkeys < INDEX_MAX_KEYS && col[nkeys] >= 0; nkeys++)
		if (idx->rd_index->indkey.values[nkeys] <= 0)
			return;
	if (nkeys == 0)
		return;
	for (int i = 0; i < nrt; i++)
	{
		int			c = rt[i].scan_key->sk_attno - 1;

		if (c >= nkeys || &keys[col[c]] != rt[i].scan_key)
			return;
	}
	for (int i = 0; i < nkeys; i++)
	{
		Oid			own = idx->rd_opcintype[i],
					sub = keys[col[i]].sk_subtype;

		if (!OidIsValid(sub))
			sub = own;
		if (!OidIsValid(get_array_type(sub)) || type_is_array(sub) || IsPolymorphicType(sub) || type_is_rowtype(sub) ||
			!OidIsValid(get_opfamily_proc(idx->rd_opfamily[i], own, sub, BTORDER_PROC)) ||
			!OidIsValid(get_opfamily_proc(idx->rd_opfamily[i], sub, sub, BTORDER_PROC)))
			return;
	}
	a = ahead_new(outerPlanState(nl));
	o = MemoryContextSwitchTo(nl->js.ps.state->es_query_cxt);
	a->nl = nl;
	a->scan = inner;
	a->rel = rel;
	a->idx = idx;
	a->keys = keys;
	a->nall = nall;
	a->nkeys = nkeys;
	a->rt = rt;
	a->nrt = nrt;
	a->ec = CreateExprContext(nl->js.ps.state);
	memcpy(a->col, col, sizeof(col));
	for (int i = 0; i < nkeys; i++)
	{
		Oid			own = idx->rd_opcintype[i],
					sub = keys[col[i]].sk_subtype;

		a->type[i] = OidIsValid(sub) ? sub : own;
		fmgr_info(get_opfamily_proc(idx->rd_opfamily[i], own, a->type[i], BTORDER_PROC), &a->rowcmp[i]);
		fmgr_info(get_opfamily_proc(idx->rd_opfamily[i], a->type[i], a->type[i], BTORDER_PROC), &a->keycmp[i]);
	}
	MemoryContextSwitchTo(o);
}

/* may this plan's rows be read before they are asked for? */
static bool
steady(Plan *p, PlannedStmt *stmt)
{
	ListCell   *lc;

	if (p == NULL)
		return true;
	if (contain_volatile_functions((Node *) p->targetlist) || contain_volatile_functions((Node *) p->qual))
		return false;
	switch (nodeTag(p))
	{
		case T_SeqScan:
		case T_IndexScan:
		case T_IndexOnlyScan:
		case T_BitmapIndexScan:
		case T_BitmapHeapScan:
		case T_TidScan:
		case T_TidRangeScan:
		case T_CteScan:
		case T_Material:
		case T_Memoize:
		case T_Sort:
		case T_IncrementalSort:
		case T_Group:
		case T_Agg:
		case T_WindowAgg:
		case T_Unique:
		case T_SetOp:
		case T_Limit:
		case T_Hash:
		case T_HashJoin:
		case T_MergeJoin:
		case T_NestLoop:
		case T_Result:
			break;
		case T_FunctionScan:
			if (contain_volatile_functions((Node *) ((FunctionScan *) p)->functions))
				return false;
			break;
		case T_ValuesScan:
			if (contain_volatile_functions((Node *) ((ValuesScan *) p)->values_lists))
				return false;
			break;
		case T_SubqueryScan:
			return steady(((SubqueryScan *) p)->subplan, stmt);
		case T_Append:
			foreach(lc, ((Append *) p)->appendplans)
				if (!steady(lfirst(lc), stmt))
					return false;
			break;
		case T_MergeAppend:
			foreach(lc, ((MergeAppend *) p)->mergeplans)
				if (!steady(lfirst(lc), stmt))
					return false;
			break;
		default:
			return false;
	}
	return steady(p->lefttree, stmt) && steady(p->righttree, stmt);
}

/* the parameters of the client's statement become constants */
static Node *
with_params(Node *n, void *list)
{
	ParamListInfo l = list;

	if (n == NULL)
		return NULL;
	if (IsA(n, Param) && ((Param *) n)->paramkind == PARAM_EXTERN)
	{
		Param	   *p = (Param *) n;

		if (l && p->paramid > 0 && p->paramid <= l->numParams)
		{
			ParamExternData tmp,
					   *v = l->paramFetch ? l->paramFetch(l, p->paramid, false, &tmp) : &l->params[p->paramid - 1];

			if (v->ptype == p->paramtype)
			{
				int16		len;
				bool		byval;

				get_typlenbyval(p->paramtype, &len, &byval);
				return (Node *) makeConst(p->paramtype, p->paramtypmod, p->paramcollid, len,
										  v->isnull ? (Datum) 0 : datumCopy(v->value, byval, len), v->isnull, byval);
			}
		}
	}
	return expression_tree_mutator(n, with_params, list);
}

/* an operator that gives the same answer on the Source, and never an error */
static bool
same_there(Oid op, Oid func, Oid coll, Node *right)
{
	List	   *l;
	ListCell   *lc;
	bool		found = false;

	if (op >= FirstNormalObjectId || func_volatile(func) != PROVOLATILE_IMMUTABLE)
		return false;
	if (OidIsValid(coll) && (coll >= FirstNormalObjectId || !get_collation_isdeterministic(coll)))
		return false;
	if (func == F_TEXTLIKE || func == F_TEXTNLIKE || func == F_BPCHARLIKE || func == F_BPCHARNLIKE)
	{
		char	   *p;

		if (!IsA(right, Const) || ((Const *) right)->constisnull)
			return false;
		p = TextDatumGetCString(((Const *) right)->constvalue);
		return strchr(p, '\\') == NULL; /* one at the end is an error */
	}
	l = get_op_index_interpretation(op);
	foreach(lc, l)
	{
		OpIndexInterpretation *x = lfirst(lc);

		/* the order of texts can differ between two servers */
		if (x->cmptype == COMPARE_EQ || x->cmptype == COMPARE_NE || !OidIsValid(coll) || coll == C_COLLATION_OID)
			found = true;
	}
	return found;
}

/* a whole-number / or % whose divisor cannot raise an error */
static bool
divides_safely(OpExpr *o)
{
	Const	   *c = list_length(o->args) == 2 ? lsecond(o->args) : NULL;
	int64		v;

	if (!c || !IsA(c, Const) || c->constisnull)
		return false;
	if (o->opfuncid == F_INT2MOD || o->opfuncid == F_INT2DIV)
		v = DatumGetInt16(c->constvalue);
	else if (o->opfuncid == F_INT4MOD || o->opfuncid == F_INT4DIV)
		v = DatumGetInt32(c->constvalue);
	else if (o->opfuncid == F_INT8MOD || o->opfuncid == F_INT8DIV)
		v = DatumGetInt64(c->constvalue);
	else
		return false;
	return v != 0 && v != -1;
}

/* anything here that must not go to the Source? */
static bool
stays_here(Node *n, void *rti)
{
	if (n == NULL)
		return false;
	switch (nodeTag(n))
	{
		case T_List:
			break;
		case T_Var:
			{
				Var		   *v = (Var *) n;

				return v->varno != *(Index *) rti || v->varattno <= 0 || v->varlevelsup != 0 || v->vartype >= FirstNormalObjectId;
			}
		case T_Const:
			return ((Const *) n)->consttype >= FirstNormalObjectId || type_is_rowtype(((Const *) n)->consttype);
		case T_RelabelType:
			if (((RelabelType *) n)->resulttype >= FirstNormalObjectId)
				return true;
			break;
		case T_BoolExpr:
		case T_NullTest:
		case T_BooleanTest:
			break;
		case T_FuncExpr:
			switch (((FuncExpr *) n)->funcid)
			{
				case F_INT4_INT2:	/* casts to a wider type */
				case F_INT8_INT2:
				case F_INT8_INT4:
				case F_NUMERIC_INT2:
				case F_NUMERIC_INT4:
				case F_NUMERIC_INT8:
				case F_FLOAT8_INT2:
				case F_FLOAT8_INT4:
				case F_FLOAT8_INT8:
				case F_LENGTH_TEXT:
					break;
				default:
					return true;
			}
			break;
		case T_OpExpr:
			{
				OpExpr	   *o = (OpExpr *) n;

				if (divides_safely(o))
					break;
				if (list_length(o->args) != 2 || !same_there(o->opno, o->opfuncid, o->inputcollid, lsecond(o->args)))
					return true;
				break;
			}
		case T_ScalarArrayOpExpr:
			{
				ScalarArrayOpExpr *o = (ScalarArrayOpExpr *) n;

				if (!same_there(o->opno, o->opfuncid, o->inputcollid, lsecond(o->args)))
					return true;
				break;
			}
		default:
			return true;
	}
	return expression_tree_walker(n, stays_here, rti);
}

static void
wish_filter(Wish *w, List *qual, Relation r, Index rti, ParamListInfo params)
{
	List	   *there = NIL;
	ListCell   *lc;
	Bitmapset  *cols = NULL;
	Node	   *n;
	int			lvl,
				c = -1;

	foreach(lc, qual)
	{
		n = with_params(lfirst(lc), params);
		if (!stays_here(n, &rti))
			there = lappend(there, n);
	}
	if (there == NIL)
		return;
	n = (Node *) make_ands_explicit(there);
	pull_varattnos(n, rti, &cols);
	while ((c = bms_next_member(cols, c)) >= 0)
		w->fcols = bms_add_member(w->fcols, c + FirstLowInvalidHeapAttributeNumber);
	ChangeVarNodes(n, rti, 1, 0);
	lvl = fixed_text();
	w->filter = deparse_expression(n, deparse_context_for(RelationGetRelationName(r), r->rd_id), false, false);
	AtEOXact_GUC(true, lvl);
}

/* add the columns an expression uses; false: it uses all */
static bool
wish_cols(Wish *w, Node *n, Index rti)
{
	Bitmapset  *cols = NULL;
	int			c = -1;

	pull_varattnos(n, rti, &cols);
	while ((c = bms_next_member(cols, c)) >= 0)
	{
		int			att = c + FirstLowInvalidHeapAttributeNumber;

		if (att == 0)
			return false;
		if (att < 0 && att != TableOidAttributeNumber)
			w->values = false;
		if (att > 0)
			w->cols = bms_add_member(w->cols, att);
	}
	return true;
}

/* used: which entries of the target list the node above reads; NULL: all */
static void
wish_scan(ScanState *s, List **used, bool counts, bool reads, Index part)
{
	Relation	r = s->ss_currentRelation;
	EState	   *es = s->ps.state;
	Plan	   *plan = s->ps.plan;
	Index		rti = ((Scan *) plan)->scanrelid;
	Relation	idx = NULL;
	Wish	   *w;
	MemoryContext o;
	ListCell   *lc;
	bool		plain = true;

	if (!r || !is_vdb(r) || !mirrored(r) || !es->es_snapshot || es->es_snapshot->snapshot_type != SNAPSHOT_MVCC ||
		IsolationIsSerializable())
		return;
	if (IsA(s, IndexScanState))
		idx = ((IndexScanState *) s)->iss_RelationDesc;
	else if (IsA(s, IndexOnlyScanState))
		idx = ((IndexOnlyScanState *) s)->ioss_RelationDesc;
	else if (!IsA(s, SeqScanState))
		return;
	if (!idx && !IsA(s, SeqScanState))
		return;					/* only explained */
	o = MemoryContextSwitchTo(es->es_query_cxt);
	w = palloc0(sizeof(Wish));
	w->ps = &s->ps;
	w->rel = r->rd_id;
	w->part = rti == part;
	w->all = !reads && !w->part;
	/* UPDATE ... WHERE CURRENT OF a cursor asks a scan which row it is at */
	w->values = reads && IsA(s, SeqScanState) && (!ActivePortal || ActivePortal->name[0] == 0);
	if (!IsA(s, IndexOnlyScanState))
	{
		wish_filter(w, plan->qual, r, rti, es->es_param_list_info);
		foreach(lc, plan->targetlist)
			plain = plain && IsA(lfirst_node(TargetEntry, lc)->expr, Var);
		foreach(lc, plan->targetlist)
		{
			TargetEntry *t = lfirst(lc);

			if (used && plain && !list_member_int(*used, t->resno))
				continue;
			if (!wish_cols(w, (Node *) t->expr, rti))
				w->all = true;
		}
		if (!wish_cols(w, (Node *) plan->qual, rti))
			w->all = true;
	}
	if (idx)
	{
		if (!heap_attisnull(idx->rd_indextuple, Anum_pg_index_indexprs, NULL) || !heap_attisnull(idx->rd_indextuple, Anum_pg_index_indpred, NULL))
			w->all = true;
		for (int i = 0; i < idx->rd_index->indnatts; i++)
			if (idx->rd_index->indkey.values[i] > 0)
				w->cols = bms_add_member(w->cols, idx->rd_index->indkey.values[i]);
			else
				w->all = true;
	}
	w->count = counts && !w->all && !idx && plan->qual == NIL && bms_is_empty(w->cols) && (es->es_top_eflags & EXEC_FLAG_BACKWARD) == 0;
	dlist_push_head(&wishes, &w->node);
	w->cb.func = wish_gone;
	w->cb.arg = w;
	MemoryContextRegisterResetCallback(es->es_query_cxt, &w->cb);
	w->real = s->ps.ExecProcNodeReal;
	ExecSetExecProcNode(&s->ps, wish_next);
	MemoryContextSwitchTo(o);
}

typedef struct
{
	int			varno;
	List	   *atts;
	bool		whole;
}			UsedCxt;

static bool
used_walk(Node *n, void *arg)
{
	UsedCxt    *u = arg;

	if (n == NULL)
		return false;
	if (IsA(n, Var) && ((Var *) n)->varno == u->varno)
	{
		if (((Var *) n)->varattno <= 0)
			u->whole = true;
		else
			u->atts = list_append_unique_int(u->atts, ((Var *) n)->varattno);
		return false;
	}
	return expression_tree_walker(n, used_walk, arg);
}

/* what a node reads of its outer or inner child; false: do not know */
static bool
used_by(Plan *p, int varno, List **atts)
{
	UsedCxt		u = {varno, NIL, false};

	used_walk((Node *) p->targetlist, &u);
	used_walk((Node *) p->qual, &u);
	switch (nodeTag(p))
	{
		case T_Agg:
			{
				Agg		   *a = (Agg *) p;
				ListCell   *lc;

				for (int i = 0; i < a->numCols; i++)
					u.atts = list_append_unique_int(u.atts, a->grpColIdx[i]);
				foreach(lc, a->chain)
				{
					Agg		   *c = lfirst(lc);

					for (int i = 0; i < c->numCols; i++)
						u.atts = list_append_unique_int(u.atts, c->grpColIdx[i]);
				}
				break;
			}
		case T_NestLoop:
			used_walk((Node *) ((Join *) p)->joinqual, &u);
			if (varno == OUTER_VAR)
			{
				ListCell   *lc;

				foreach(lc, ((NestLoop *) p)->nestParams)
					used_walk((Node *) ((NestLoopParam *) lfirst(lc))->paramval, &u);
			}
			break;
		case T_HashJoin:
			used_walk((Node *) ((Join *) p)->joinqual, &u);
			used_walk((Node *) ((HashJoin *) p)->hashclauses, &u);
			used_walk((Node *) ((HashJoin *) p)->hashkeys, &u);
			break;
		default:
			return false;
	}
	*atts = u.atts;
	return !u.whole;
}

typedef struct
{
	bool		reads;			/* the statement only reads */
	Index		part;			/* the table it deletes from, if nobody needs the whole rows, or 0 */
}			WishCxt;

static bool
wish_plan(PlanState *s, void *arg)
{
	bool		reads = ((WishCxt *) arg)->reads;
	Index		part = ((WishCxt *) arg)->part;

	if (s == NULL)
		return false;
	if (IsA(s, AggState) || IsA(s, NestLoopState) || IsA(s, HashJoinState))
	{
		for (int side = 0; side < 2; side++)
		{
			PlanState  *c = side ? innerPlanState(s) : outerPlanState(s);
			List	   *atts = NIL;

			if (!c || (!IsA(c, SeqScanState) && !IsA(c, IndexScanState) && !IsA(c, IndexOnlyScanState)) || wish_of(c))
				continue;
			if (used_by(s->plan, side ? INNER_VAR : OUTER_VAR, &atts))
				wish_scan((ScanState *) c, &atts, IsA(s, AggState) && ((Agg *) s->plan)->aggstrategy == AGG_PLAIN, reads, part);
		}
	}
	else if ((IsA(s, SeqScanState) || IsA(s, IndexScanState) || IsA(s, IndexOnlyScanState)) && !wish_of(s))
		wish_scan((ScanState *) s, NULL, false, reads, part);
	return planstate_tree_walker(s, wish_plan, arg);
}

/*
 * The table a DELETE takes rows from, if their address and identity are enough
 * to do it, apart from the columns its conditions use: no trigger, foreign key
 * or RETURNING looks at the deleted rows.
 */
static Index
only_deletes(QueryDesc *q)
{
	PlannedStmt *p = q->plannedstmt;
	ModifyTableState *m = (ModifyTableState *) q->planstate;
	TriggerDesc *g;

	if (p->commandType != CMD_DELETE || p->hasModifyingCTE || !IsA(m, ModifyTableState) || m->mt_nrels != 1 ||
		m->resultRelInfo[0].ri_projectReturning || waits(q->planstate, p))
		return 0;
	g = m->resultRelInfo[0].ri_RelationDesc->trigdesc;
	if (g && (g->trig_delete_before_row || g->trig_delete_after_row || g->trig_delete_instead_row || g->trig_delete_old_table))
		return 0;
	return m->resultRelInfo[0].ri_RangeTableIndex;
}

/* every nested loop in the part of the plan that runs once */
static void
ahead_plan(PlanState *s, PlannedStmt *p)
{
	if (s == NULL)
		return;
	switch (nodeTag(s))
	{
		case T_NestLoopState:
			if (steady(s->plan->lefttree, p))
				ahead_loop((NestLoopState *) s);
			ahead_plan(outerPlanState(s), p);
			break;
		case T_ModifyTableState:
			{
				ModifyTableState *m = (ModifyTableState *) s;
				Relation	r = m->resultRelInfo[0].ri_RelationDesc;

				if ((m->operation == CMD_UPDATE || m->operation == CMD_DELETE) && m->mt_nrels == 1 && is_vdb(r) &&
					AttributeNumberIsValid(m->resultRelInfo[0].ri_RowIdAttNo) && mirrored(r) &&
					steady(s->plan->lefttree, p) && waits(s, p))
					ahead_new(outerPlanState(s))->target = &m->resultRelInfo[0];
				ahead_plan(outerPlanState(s), p);
				break;
			}
		case T_HashJoinState:
		case T_MergeJoinState:
			ahead_plan(outerPlanState(s), p);
			ahead_plan(innerPlanState(s), p);
			break;
		case T_SubqueryScanState:
			ahead_plan(((SubqueryScanState *) s)->subplan, p);
			break;
		case T_AppendState:
			for (int i = 0; i < ((AppendState *) s)->as_nplans; i++)
				ahead_plan(((AppendState *) s)->appendplans[i], p);
			break;
		case T_HashState:
		case T_SortState:
		case T_IncrementalSortState:
		case T_MaterialState:
		case T_GroupState:
		case T_AggState:
		case T_WindowAggState:
		case T_UniqueState:
		case T_LimitState:
		case T_LockRowsState:
		case T_ResultState:
			ahead_plan(outerPlanState(s), p);
			break;
		default:
			break;
	}
}

/*
 * ---- the client's statements ----
 * Go passes on what a client sends, so it sees each statement before PostgreSQL
 * does, and what comes here is what the plug-ins made of it. When the statement
 * has ended, Go is told how (vdb.query.completed). Only what the client sent
 * counts, not what functions and triggers run.
 */
static bool refusing;			/* the error is a plug-in's: the statement never ran */
static post_parse_analyze_hook_type prev_analyze;
static ProcessUtility_hook_type prev_utility;
static ExecutorFinish_hook_type prev_finish;
static emit_log_hook_type prev_log;
static struct
{
	bool		on,
				ended;			/* but its transaction may still have to */
	char	   *text;
	TimestampTz start;
	uint64		changed,
				sent;
	int			code;			/* of the error */
	bool		no_locks;		/* PostgreSQL's lock table was full */
}			said;

static void
said_send(void)
{
	StringInfoData b;

	said.on = false;
	if (!in_rpc)
	{
		frame(&b, 'y');
		sstr(&b, said.text);
		pq_sendint64(&b, GetCurrentTimestamp() - said.start);
		pq_sendint64(&b, said.changed);
		pq_sendint64(&b, said.sent);
		sstr(&b, said.code ? unpack_sql_state(said.code) : "");
		pq_sendint32(&b, said.no_locks ? max_locks_per_xact * (MaxBackends + max_prepared_xacts) : 0);
		/* No answer: a client may send any number of statements that ask Go nothing. */
		put(&b);
		pfree(b.data);
	}
	pfree(said.text);
	said.text = NULL;
}

/* the transaction has ended, and with it the statement */
static void
said_done(void)
{
	if (said.on && said.ended)
		said_send();
}

/* a statement of the client's begins; from and len say where it stands in the text */
static void
said_begins(const char *text, int from, int len)
{
	if (!client || depth > 0 || !debug_query_string || strcmp(text, debug_query_string) != 0)
		return;
	if (said.on)				/* a portal that was not read to its end */
		said_send();
	text = CleanQuerytext(text, &from, &len);
	memset(&said, 0, sizeof(said));
	said.text = MemoryContextStrdup(TopMemoryContext, pnstrdup(text, len));
	said.start = GetCurrentStatementStartTimestamp();
	said.on = true;
}

/* it has ended; follows: the end of the transaction is still to come */
static void
said_ends(bool follows)
{
	if (!said.on || depth > 0)
		return;
	said.ended = true;
	if (!follows)
		said_send();
}

static void
log_hook(ErrorData *d)
{
	if (prev_log)
		prev_log(d);
	if (refusing)
	{
		refusing = false;
		return;
	}
	if (!client || d->elevel != ERROR || in_rpc || !debug_query_string)
		return;
	if (!said.on)
		said_begins(debug_query_string, -1, 0);
	if (!said.on)
		return;
	said.code = d->sqlerrcode;
	said.no_locks = d->sqlerrcode == ERRCODE_OUT_OF_MEMORY && d->filename && strcmp(d->filename, "lock.c") == 0;
	said_ends(!IsAbortedTransactionBlockState());
}

static void
finish_hook(QueryDesc *q)
{
	depth++;
	PG_TRY();
	{
		if (prev_finish)
			prev_finish(q);
		else
			standard_ExecutorFinish(q);
	}
	PG_FINALLY();
	{
		depth--;
	}
	PG_END_TRY();
	if (q->operation != CMD_SELECT)
		said_ends(!IsTransactionBlock());
}

/*
 * COPY stores up to a thousand rows before it adds the first index entry. Where
 * rows go to Go one by one, each has to be complete before the next one comes.
 * PostgreSQL works that way if the COPY has a volatile condition, so it gets
 * one that is always true.
 */
static PlannedStmt *
copy_by_row(PlannedStmt *p)
{
	CopyStmt   *c = (CopyStmt *) p->utilityStmt;
	Relation	r;
	bool		alone;
	char		was = run.op;
	A_Const    *zero = makeNode(A_Const);
	Node	   *yes;

	if (!c->is_from || !c->relation)
		return p;
	r = table_openrv_extended(c->relation, RowExclusiveLock, true);
	if (!r)
		return p;
	run.op = 'I';
	alone = r->rd_rel->relkind == RELKIND_PARTITIONED_TABLE || (is_vdb(r) && !terms_of(r, 'I'));
	run.op = was;
	table_close(r, NoLock);
	if (!alone)
		return p;
	p = copyObject(p);
	c = (CopyStmt *) p->utilityStmt;
	zero->val.ival.type = T_Integer;
	zero->val.ival.ival = 0;
	yes = (Node *) makeSimpleA_Expr(AEXPR_OP, ">=", (Node *) makeFuncCall(SystemFuncName("random"), NIL, COERCE_EXPLICIT_CALL, -1),
									(Node *) zero, -1);
	c->whereClause = c->whereClause ? (Node *) makeBoolExpr(AND_EXPR, list_make2(c->whereClause, yes), -1) : yes;
	return p;
}

typedef struct
{
	Oid			rel;
	RelFileNumber file;
} Storage;

/* the mirrored tables an ALTER TABLE names, and where their rows are now */
static List *
storage_before(AlterTableStmt *a)
{
	Oid			rel = a->relation ? RangeVarGetRelid(a->relation, NoLock, true) : InvalidOid;
	List	   *all = NIL;
	ListCell   *l;

	if (!OidIsValid(rel))
		return NIL;
	LockRelationOid(rel, AlterTableGetLockLevel(a->cmds));
	foreach(l, find_all_inheritors(rel, AlterTableGetLockLevel(a->cmds), NULL))
	{
		Relation	r = try_relation_open(lfirst_oid(l), NoLock);

		if (!r)
			continue;
		if (is_vdb(r) && mirrored(r))
		{
			Storage    *s = palloc(sizeof(Storage));

			s->rel = r->rd_id;
			s->file = r->rd_locator.relNumber;
			all = lappend(all, s);
		}
		relation_close(r, NoLock);
	}
	return all;
}

/*
 * A rewrite copies the rows, the Source's among them, into new storage, which
 * takes the table's place. From then on the Source's rows are gone, as after a
 * TRUNCATE; the copies are VDB's own.
 */
static void
storage_after(List *before)
{
	ListCell   *l;

	foreach(l, before)
	{
		Storage    *s = lfirst(l);
		Relation	r = try_relation_open(s->rel, NoLock);

		if (!r)
			continue;
		if (r->rd_locator.relNumber != s->file)
			truncated(r);
		relation_close(r, NoLock);
	}
}

/*
 * A column added with a default is not written into the rows that were there:
 * the catalog holds the value for them. VACUUM FULL and CLUSTER drop it, as
 * they write every row they copy in full, but they copy none of the Source's,
 * which still need it. So it is noted before and put back after.
 */
typedef struct
{
	Oid			rel;
	AttrNumber	col;
	Datum		value;
} Missing;

static bool
rewrites_in_place(Node *n)
{
	ListCell   *l;

	if (IsA(n, ClusterStmt))
		return true;
	if (IsA(n, VacuumStmt))
		foreach(l, ((VacuumStmt *) n)->options)
			if (strcmp(((DefElem *) lfirst(l))->defname, "full") == 0 && defGetBoolean(lfirst(l)))
			return true;
	return false;
}

static List *
missing_before(MemoryContext keep)
{
	Relation	c = table_open(RelationRelationId, AccessShareLock);
	SysScanDesc s = systable_beginscan(c, InvalidOid, false, NULL, 0, NULL);
	List	   *rels = NIL,
			   *all = NIL;
	HeapTuple	t;
	ListCell   *l;

	while (HeapTupleIsValid(t = systable_getnext(s)))
		rels = lappend_oid(rels, ((Form_pg_class) GETSTRUCT(t))->oid);
	systable_endscan(s);
	table_close(c, AccessShareLock);
	foreach(l, rels)
	{
		Relation	r = lfirst_oid(l) < FirstNormalObjectId ? NULL : try_relation_open(lfirst_oid(l), AccessShareLock);

		if (!r)
			continue;
		for (int i = 0; is_vdb(r) && mirrored(r) && i < RelationGetNumberOfAttributes(r); i++)
		{
			Form_pg_attribute a = TupleDescAttr(RelationGetDescr(r), i);
			bool		nul;
			Datum		v;
			MemoryContext was;
			Missing    *m;

			if (a->attisdropped || !a->atthasmissing)
				continue;
			v = getmissingattr(RelationGetDescr(r), i + 1, &nul);
			if (nul)
				continue;
			was = MemoryContextSwitchTo(keep);
			m = palloc(sizeof(Missing));
			m->rel = r->rd_id;
			m->col = i + 1;
			m->value = datumCopy(v, a->attbyval, a->attlen);
			all = lappend(all, m);
			MemoryContextSwitchTo(was);
		}
		relation_close(r, AccessShareLock);
	}
	return all;
}

static void
missing_after(List *before)
{
	ListCell   *l;

	PushActiveSnapshot(GetTransactionSnapshot());
	foreach(l, before)
	{
		Missing    *m = lfirst(l);
		Relation	r = try_relation_open(m->rel, NoLock);

		if (!r)
			continue;
		if (!TupleDescAttr(RelationGetDescr(r), m->col - 1)->atthasmissing)
		{
			LockRelationOid(m->rel, AccessExclusiveLock);
			StoreAttrMissingVal(r, m->col, m->value);
			CommandCounterIncrement();
		}
		relation_close(r, NoLock);
	}
	PopActiveSnapshot();
}

static void
utility_hook(PlannedStmt *p, const char *text, bool keep, ProcessUtilityContext c, ParamListInfo params, QueryEnvironment *env, DestReceiver *dest, QueryCompletion *qc)
{
	bool		aborted = IsAbortedTransactionBlockState(),
				follows,
				was_altering = altering;
	List	   *stored = NIL,
			   *missing = NIL;
	MemoryContext noted = NULL;

	if (c == PROCESS_UTILITY_TOPLEVEL)
		said_begins(text, p->stmt_location, p->stmt_len);
	/* the statement may end the transaction, or be freed with it */
	follows = IsA(p->utilityStmt, TransactionStmt) && !aborted &&
		(((TransactionStmt *) p->utilityStmt)->kind == TRANS_STMT_COMMIT || ((TransactionStmt *) p->utilityStmt)->kind == TRANS_STMT_ROLLBACK);
	if (IsA(p->utilityStmt, CopyStmt))
		p = copy_by_row(p);
	/* PostgreSQL does not call access_hook() for all it can change */
	if (client && !aborted && IsA(p->utilityStmt, AlterTableStmt) && ((AlterTableStmt *) p->utilityStmt)->relation)
		ddl_note(&redefined, RangeVarGetRelid(((AlterTableStmt *) p->utilityStmt)->relation, NoLock, true));
	depth++;
	PG_TRY();
	{
		if (client && !aborted && IsA(p->utilityStmt, AlterTableStmt))
		{
			stored = storage_before((AlterTableStmt *) p->utilityStmt);
			altering = stored != NIL;
		}
		if (client && !aborted && rewrites_in_place(p->utilityStmt))
		{
			/* VACUUM ends transactions, and with them what they hold */
			noted = AllocSetContextCreate(TopMemoryContext, "vdb missing values", ALLOCSET_SMALL_SIZES);
			missing = missing_before(noted);
		}
		if (prev_utility)
			prev_utility(p, text, keep, c, params, env, dest, qc);
		else
			standard_ProcessUtility(p, text, keep, c, params, env, dest, qc);
		if (IsA(p->utilityStmt, CopyStmt))
			flush_and_hear();
		if (stored)
			storage_after(stored);
		if (missing)
			missing_after(missing);
		/*
		 * REFRESH writes a new table and swaps it in: the old one hears
		 * nothing, so say here that its Source rows are gone.
		 */
		if (client && IsA(p->utilityStmt, RefreshMatViewStmt) && !((RefreshMatViewStmt *) p->utilityStmt)->concurrent)
		{
			Relation	r = table_openrv(((RefreshMatViewStmt *) p->utilityStmt)->relation, NoLock);

			if (is_vdb(r) && mirrored(r))
				truncated(r);
			table_close(r, NoLock);
		}
		if (depth == 1 && (redefined || dropped))
			ddl_say();
		if (client)
			object_say(p, text);
	}
	PG_FINALLY();
	{
		depth--;
		altering = was_altering;
		old_desc = NULL;
		if (noted)
			MemoryContextDelete(noted);
	}
	PG_END_TRY();
	if (depth > 0 || !said.on)
		return;
	if (qc && (qc->commandTag == CMDTAG_FETCH || qc->commandTag == CMDTAG_SELECT))
		said.sent = qc->nprocessed;
	else if (qc && qc->commandTag == CMDTAG_COPY)
		said.changed = qc->nprocessed;
	said_ends(follows || !IsTransactionBlock());
}

/*
 * A statement that a plug-in refused comes as a SELECT of the reason, marked by
 * Go. It fails here, so that it has the usual effect on the transaction.
 */
#define REFUSED "SELECT /* refused by a plugin of VDB */ "

static void
analyze_hook(ParseState *ps, Query *q, JumbleState *j)
{
	if (client && depth == 0 && ps->p_sourcetext && strncmp(ps->p_sourcetext, REFUSED, strlen(REFUSED)) == 0 && list_length(q->targetList) == 1)
	{
		Node	   *why = (Node *) linitial_node(TargetEntry, q->targetList)->expr;

		if (IsA(why, Const) && !((Const *) why)->constisnull && ((Const *) why)->consttype == TEXTOID)
		{
			refusing = true;
			ereport(ERROR, (errcode(ERRCODE_INSUFFICIENT_PRIVILEGE), errmsg("%s", TextDatumGetCString(((Const *) why)->constvalue))));
		}
	}
	if (prev_analyze)
		prev_analyze(ps, q, j);
}

extern PGDLLEXPORT void vdb_login(void);

/* vdb_login.so calls this when PostgreSQL has let a client into its database */
PGDLLEXPORT void
vdb_login(void)
{
	if (MyBackendType == B_BACKEND && MyProcPort && sock < 0)
		hello_as(MyProcPort);
}

static void
start_hook(QueryDesc *q, int eflags)
{
	PlannedStmt *p = q->plannedstmt;
	ListCell   *lc;
	WishCxt		w;

	said_begins(q->sourceText, p->stmt_location, p->stmt_len);
	if (prev_start)
		prev_start(q, eflags);
	else
		standard_ExecutorStart(q, eflags);
	if ((q->estate->es_top_eflags & EXEC_FLAG_EXPLAIN_ONLY) != 0 || p->parallelModeNeeded || !OidIsValid(get_namespace_oid("vdb", true)))
		return;
	w.reads = p->commandType == CMD_SELECT && p->rowMarks == NIL && !p->hasModifyingCTE;
	w.part = only_deletes(q);
	wish_plan(q->planstate, &w);
	if ((q->estate->es_top_eflags & (EXEC_FLAG_BACKWARD | EXEC_FLAG_REWIND)) != 0 || p->hasModifyingCTE)
		return;
	foreach(lc, p->subplans)
		if (lfirst(lc) && !steady(lfirst(lc), p))
			return;
	ahead_plan(q->planstate, p);
}

/*
 * DELETE of every row of a table, in one step for the Source's: one entry in the
 * touched list hides them all. PostgreSQL then deletes the rows VDB has stored,
 * as always. Only when nobody needs the single rows, nobody else holds or has
 * changed one that this statement cannot see, and Go agrees; otherwise the rows
 * go one by one. The answer is how many of the Source's rows went, or -1.
 */
static int64
delete_every(QueryDesc *q)
{
	ModifyTableState *m = (ModifyTableState *) q->planstate;
	Snapshot	s = q->estate->es_snapshot;
	PlanState  *scan;
	Relation	r;
	TriggerDesc *g;
	StringInfoData b;
	LOCKTAG		all;
	int64		n = -1;
	int			known;

	if (!IsA(m, ModifyTableState) || m->operation != CMD_DELETE || m->mt_nrels != 1 || q->instrument_options != 0 ||
		IsolationIsSerializable() || s->snapshot_type != SNAPSHOT_MVCC || q->estate->es_crosscheck_snapshot != InvalidSnapshot)
		return -1;
	scan = outerPlanState(m);
	r = m->resultRelInfo[0].ri_RelationDesc;
	g = r->trigdesc;
	if (!IsA(scan, SeqScanState) || scan->plan->qual != NIL || ((SeqScanState *) scan)->ss.ss_currentRelation != r ||
		m->resultRelInfo[0].ri_projectReturning || !is_vdb(r) || !mirrored(r) ||
		(g && (g->trig_delete_after_row || g->trig_delete_before_statement || g->trig_delete_after_statement || g->trig_delete_old_table)) ||
		!terms_of(r, 'E'))
		return -1;
	flush();
	known = untouched(r, s);
	if (known == 2)
		return -1;
	cur.rel = r;
	all_tag(&all);
	if (!try_lock(&all, every(3)))
		return -1;
	if (known == 1 ? !untouched(r, s) : tl_unseen(r, s))
		known = -1;
	if (known >= 0)
	{
		rq_rel(&b, 'E', r);
		pq_sendbyte(&b, known);
		cur.snap = s;
		cur.ndirty = 0;
		cur.cid = q->estate->es_output_cid;
		rpc(&b);
		n = pq_getmsgint64(&in);
	}
	if (n < 0)
	{
		cur.rel = r;
		all_tag(&all);
		LockRelease(&all, every(3), false);
	}
	return n;
}

/*
 * A statement's rows may go in batches when nothing of the client's runs in
 * between that could see the table, or catch an error that belongs to the
 * statement: no function or domain of a client's in the plan, and no other
 * statement inside it that writes. terms_of() looks at the table's own.
 */
static void
run_hook(QueryDesc *q, ScanDirection dir, uint64 count)
{
	PlannedStmt *p = q->plannedstmt;
	CmdType		c = p->commandType;
	ListCell   *lc;
	char		op = c == CMD_INSERT ? 'I' : c == CMD_UPDATE ? 'U' : c == CMD_DELETE ? 'D' : 0;
	char		was_op = run.op;
	bool		was_back = run.back,
				comes_back = c != CMD_SELECT || p->rowMarks != NIL || p->hasModifyingCTE;
	char		was_keep = run.keep;
	Oid			was_emptied = run.emptied;
	bool		was_on = run.on;
	int64		gone = -1;

	if (c == CMD_SELECT && q->dest && (q->dest->mydest == DestIntoRel || q->dest->mydest == DestTransientRel))
		op = 'I';
	if (p->hasModifyingCTE)
		op = 0;
	foreach(lc, p->invalItems)
		if (lfirst_node(PlanInvalItem, lc)->cacheId == PROCOID || lfirst_node(PlanInvalItem, lc)->cacheId == TYPEOID)
			op = 0;
	PG_TRY();
	{
		depth++;
		run.op = op;
		run.keep = !comes_back ? KEEP_NONE : waits(q->planstate, p) ? KEEP_ALL : KEEP_RECENT;
		run.back = (q->estate->es_top_eflags & EXEC_FLAG_BACKWARD) != 0;
		run.emptied = InvalidOid;
		run.on = true;
		if (op == 'D' && (gone = delete_every(q)) >= 0)
			run.emptied = ((ModifyTableState *) q->planstate)->resultRelInfo[0].ri_RelationDesc->rd_id;
		if (prev_run)
			prev_run(q, dir, count);
		else
			standard_ExecutorRun(q, dir, count);
		flush_and_hear();
		standing_ends();
		if (gone > 0)
		{
			q->estate->es_processed += gone;
			q->estate->es_total_processed += gone;
		}
	}
	PG_FINALLY();
	{
		depth--;
		run.op = was_op;
		run.back = was_back;
		run.keep = was_keep;
		run.emptied = was_emptied;
		run.on = was_on;
	}
	PG_END_TRY();
	if (depth > 0 || !said.on)
		return;
	if (c == CMD_SELECT || p->hasReturning)
		said.sent += q->estate->es_processed;
	if (c != CMD_SELECT)
		said.changed += q->estate->es_processed;
	else if (count == 0 || q->estate->es_processed < count)
		said_ends(!IsTransactionBlock());
}

static void
subxact_cb(SubXactEvent e, SubTransactionId my, SubTransactionId parent, void *a)
{
	if (e == SUBXACT_EVENT_ABORT_SUB)
	{
		give_up_batch();
		ddl_forget();			/* the rest was said when the savepoint began */
	}
	else
	{
		flush();
		if (e != SUBXACT_EVENT_COMMIT_SUB && (redefined || dropped))
			ddl_say();
	}
	if (e == SUBXACT_EVENT_START_SUB)
	{
		if (nsub >= lengthof(subs))
			ereport(ERROR, (errmsg("VDB does not support this many nested savepoints")));
		subs[nsub++] = my;
		if (touched_xact)
			simple('s', my);
	}
	else if (e == SUBXACT_EVENT_COMMIT_SUB || e == SUBXACT_EVENT_ABORT_SUB)
	{
		if (nsub > 0)
			nsub--;
		if (touched_xact && !in_rpc)
			simple(e == SUBXACT_EVENT_COMMIT_SUB ? 'q' : 'a', my);
	}
}

/*
 * Does this index put texts in an order the Source may not share? "C" and the
 * built-in collations order the same on every server.
 */
static bool
orders_text(IndexOptInfo *index)
{
	for (int i = 0; i < index->nkeycolumns; i++)
	{
		Oid			c = index->indexcollations[i];

		if (OidIsValid(c) && c != C_COLLATION_OID)
			return true;
	}
	return false;
}

static void
relinfo(PlannerInfo *root, Oid relid, bool inh, RelOptInfo *rel)
{
	ListCell   *lc;

	if (prev_relinfo)
		prev_relinfo(root, relid, inh, rel);
	if (relid < FirstNormalObjectId)
		return;
	if (!OidIsValid(touched_oid(relid, 't')))
		return;
	rel->rel_parallel_workers = 0;
	/* such an index merges the Source's rows into VDB's order: leave it out */
	if (local_text_order)
		foreach(lc, rel->indexlist)
		{
			if (orders_text((IndexOptInfo *) lfirst(lc)))
				rel->indexlist = foreach_delete_current(rel->indexlist, lc);
		}
	foreach(lc, rel->indexlist)
	{
		IndexOptInfo *i = lfirst(lc);

		if (i->relam != BTREE_AM_OID)
			rel->indexlist = foreach_delete_current(rel->indexlist, lc);
		else
			i->amhasgetbitmap = i->amcanparallel = i->amcanmarkpos = false;
	}
}

Datum
vdb_heap_handler(PG_FUNCTION_ARGS)
{
	PG_RETURN_POINTER(&vam);
}

/* Go's request counters, for tests */
Datum
vdb_requests(PG_FUNCTION_ARGS)
{
	StringInfoData b;

	rq(&b, 'Q');
	rpc(&b);
	PG_RETURN_TEXT_P(cstring_to_text(gstr()));
}

/* the schema copy is done: Go loads every table into vdb-core's catalog */
Datum
vdb_load(PG_FUNCTION_ARGS)
{
	Relation	c = table_open(RelationRelationId, AccessShareLock);
	SysScanDesc s = systable_beginscan(c, InvalidOid, false, NULL, 0, NULL);
	List	   *all = NIL;
	HeapTuple	t;
	ListCell   *l;

	while (HeapTupleIsValid(t = systable_getnext(s)))
		all = lappend_oid(all, ((Form_pg_class) GETSTRUCT(t))->oid);
	systable_endscan(s);
	table_close(c, AccessShareLock);
	foreach(l, all)
	{
		Relation	r = lfirst_oid(l) < FirstNormalObjectId ? NULL : try_relation_open(lfirst_oid(l), AccessShareLock);
		StringInfoData b;

		if (!r)
			continue;
		if (is_vdb(r) && mirrored(r))
		{
			rq_rel(&b, 'l', r);
			rpc(&b);
		}
		relation_close(r, AccessShareLock);
	}
	PG_RETURN_VOID();
}

void
_PG_init(void)
{
	DefineCustomStringVariable("vdb.socket", "the VDB program's socket", NULL, &sock_path, "/run/vdb/engine.sock", PGC_SIGHUP, 0, NULL, NULL, NULL);
	DefineCustomIntVariable("vdb.client", "the number the VDB program gave this client", NULL, &client_token, 0, INT_MIN, INT_MAX, PGC_BACKEND, 0, NULL, NULL, NULL);
	DefineCustomBoolVariable("vdb.local_text_order", "the Source orders texts differently, so indexes on texts are not used for mirrored tables",
							 NULL, &local_text_order, false, PGC_SUSET, 0, NULL, NULL, NULL);
	CacheRegisterRelcacheCallback(desc_rel_cb, 0);
	CacheRegisterSyscacheCallback(RELNAMENSP, lists_cb, (Datum) 0);
	CacheRegisterSyscacheCallback(NAMESPACEOID, lists_cb, (Datum) 0);
	CacheRegisterSyscacheCallback(NAMESPACEOID, desc_sys_cb, 0);
	heap = GetHeapamTableAmRoutine();
	vam = *heap;
	vam.slot_callbacks = t_slot;
	vam.scan_begin = t_begin;
	vam.scan_end = t_end;
	vam.scan_rescan = t_rescan;
	vam.scan_getnextslot = t_next;
	vam.index_fetch_begin = t_ifbegin;
	vam.index_fetch_tuple = t_iftuple;
	vam.tuple_fetch_row_version = t_fetchver;
	vam.tuple_tid_valid = t_tidvalid;
	vam.tuple_get_latest_tid = t_latest;
	vam.tuple_satisfies_snapshot = t_satisfies;
	vam.tuple_insert = t_insert;
	vam.tuple_insert_speculative = t_insspec;
	vam.tuple_complete_speculative = t_compspec;
	vam.multi_insert = t_multi;
	vam.tuple_delete = t_delete;
	vam.tuple_update = t_update;
	vam.tuple_lock = t_lock;
	vam.relation_set_new_filelocator = t_newfile;
	vam.relation_nontransactional_truncate = t_trunc;
	vam.index_build_range_scan = t_build;
	vam.index_validate_scan = t_validate;
	vam.relation_copy_for_cluster = t_cluster;
	vam.relation_estimate_size = t_est;
	vam.scan_analyze_next_block = t_analyze;

	nbt = *(IndexAmRoutine *) DatumGetPointer(DirectFunctionCall1(bthandler, (Datum) 0));
	vbt = nbt;
	vbt.ambeginscan = v_beginscan;
	vbt.amrescan = v_rescan;
	vbt.amendscan = v_endscan;
	vbt.amgettuple = v_gettuple;
	vbt.aminsert = v_insert;
	vbt.amgetbitmap = NULL;
	vbt.ammarkpos = NULL;
	vbt.amrestrpos = NULL;
	vbt.amcanparallel = false;

	RegisterXactCallback(xact_cb, NULL);
	RegisterSubXactCallback(subxact_cb, NULL);
	prev_relinfo = get_relation_info_hook;
	get_relation_info_hook = relinfo;
	prev_run = ExecutorRun_hook;
	ExecutorRun_hook = run_hook;
	prev_start = ExecutorStart_hook;
	ExecutorStart_hook = start_hook;
	prev_finish = ExecutorFinish_hook;
	ExecutorFinish_hook = finish_hook;
	prev_utility = ProcessUtility_hook;
	ProcessUtility_hook = utility_hook;
	prev_analyze = post_parse_analyze_hook;
	post_parse_analyze_hook = analyze_hook;
	prev_access = object_access_hook;
	object_access_hook = access_hook;
	prev_log = emit_log_hook;
	emit_log_hook = log_hook;
}
