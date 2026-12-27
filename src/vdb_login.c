/*
 * vdb_login: PostgreSQL has no hook for the moment a client is in. It loads the
 * libraries of session_preload_libraries then, after the password, the database
 * and the right to connect have been checked. So this one only calls vdb.so.
 */
#include "postgres.h"
#include "fmgr.h"

PG_MODULE_MAGIC;

void
_PG_init(void)
{
	((void (*) (void)) load_external_function("vdb", "vdb_login", true, NULL)) ();
}
