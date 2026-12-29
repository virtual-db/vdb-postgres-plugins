# vdb-postgres-plugins

The C half of VDB for Postgres. `src/vdb.c` becomes `vdb.so` and `src/vdb_login.c` becomes `vdb_login.so`. An unmodified PostgreSQL 18 loads them.

VDB keeps a database's changes apart from the Source it was made from. These libraries carry each request to the Go engine ([`vdb-postgres-engine`](https://github.com/virtual-db/vdb-postgres-engine)) and call PostgreSQL's own storage, lock and comparison functions. They decide nothing: which rows count is decided in Go. The image is built and published by [`vdb-postgres`](https://github.com/virtual-db/vdb-postgres).

## What they do

- **Rows and writes.** Changed rows are ordinary heap rows in VDB's own tables. Each table copied from the Source has a companion list of the Source rows that changed, `vdb.t_<oid>`.
- **Plans.** A statement's plan says what a scan is for: the columns used, the conditions that give the same answer on the Source, whether rows are only counted, and the next keys a join will look up. Go decides what to make of it, and PostgreSQL checks the conditions again.
- **Statistics.** `ANALYZE` sees only the rows VDB stores. While the Source's part of a table is the larger one, the statistics copied from the Source stay as they are.
- **New storage.** `REFRESH MATERIALIZED VIEW` and an `ALTER TABLE` that rewrites a table put a new table in the old one's place, so `vdb.so` tells Go that the Source's rows are gone, as after a `TRUNCATE`. The rewrite reads the Source's rows with the old columns. `VACUUM FULL` and `CLUSTER` leave the Source's rows in place, so `vdb.so` keeps the values the catalog holds for columns added since, which PostgreSQL would drop.
- **Outcomes.** `vdb.so` reports when a row is stored with its index entries and when a transaction is committed or rolled back, so plugins hear of a change only after it happened.
- **Client DDL.** It tells Go of tables, views, routines and triggers that a statement made, changed or dropped.
- **Text order.** With `vdb.local_text_order` on, indexes on texts are not used for Source tables. VDB sets this for a database whose Source orders texts differently.
- **Login.** PostgreSQL has no hook for the moment a client has been let in, so `vdb_login` is a second, tiny library.

A `DELETE` without a condition goes to Go as one request, after `vdb.so` has locked all of the table's Source rows. It goes row by row when the statement has `RETURNING`, a `WITH` part or other tables, runs under `EXPLAIN ANALYZE`, the table has `DELETE` triggers, is referenced by a foreign key or is a partitioned parent, the transaction is `SERIALIZABLE`, or another session holds a lock this statement cannot pass.

One gap is known: when a function that an index uses catches errors in a block of its own, a row's event can come before its last index entry.

## Setup in a server

```
shared_preload_libraries = 'vdb'
session_preload_libraries = 'vdb_login'
vdb.socket = '/run/vdb/engine.sock'
```

`vdb-postgres` does the rest: it creates the three functions and points the `heap` access method at VDB's handler.

## Build

```sh
make build PGBIN=/path/to/postgresql-18/bin    # builds and installs into that PostgreSQL
build/postgres.sh ~/pg18                       # if you have no PostgreSQL 18 with its headers
```

Built and tested on Linux x86-64. CI builds it on every pull request.

## License

Elastic License 2.0 (ELv2). See [LICENSE.md](LICENSE.md). PostgreSQL has its own permissive licence, so these libraries do not need the GPL as the MySQL plugins do.
