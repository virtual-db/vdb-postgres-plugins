#!/bin/bash
# Builds vdb.so and installs it into the PostgreSQL 18 whose bin directory is PGBIN.
set -eo pipefail; cd "$(dirname "$0")/../src"; C="${PGBIN:?set PGBIN to a PostgreSQL 18 bin directory}/pg_config"
"$C" --version | grep -q "^PostgreSQL 18" || { echo "vdb.so needs PostgreSQL 18, this is $("$C" --version)"; exit 1; }
rm -f vdb*.o vdb*.so vdb*.bc   # they may come from another PostgreSQL build
make -s -f "$("$C" --pgxs)" MODULES="vdb vdb_login" PGXS="$("$C" --pgxs)" PG_CONFIG="$C" install 2>&1 | { grep -E "error|warning:|\*\*\*" && exit 1 || true; }
chmod a+r "$("$C" --pkglibdir)"/vdb.* "$("$C" --pkglibdir)"/vdb_login.*
echo "vdb.so and vdb_login.so installed in $("$C" --pkglibdir)"
