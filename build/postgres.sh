#!/bin/bash
# Downloads and builds PostgreSQL 18.7 with assertions, for CI and the tests.
# usage: postgres.sh DIR   then: PGBIN=DIR/18/bin PGSRC=DIR/src
set -e; D=$(mkdir -p "$1"; cd "$1"; pwd); mkdir -p "$D/src"; cd "$D/src"
[ -f configure ] || curl -fsSL https://codeload.github.com/postgres/postgres/tar.gz/refs/tags/REL_18_7 | tar xz --strip-components=1
[ -f config.status ] || ./configure --prefix="$D/18" --without-icu --without-readline --without-zlib --with-ssl=openssl --enable-cassert CFLAGS="-O1 -g0" >"$D/configure.log"
J=$(getconf _NPROCESSORS_ONLN); make -s -j "$J" >"$D/build.log" 2>&1; make -s install >>"$D/build.log" 2>&1
make -s -C src/test/isolation -j "$J" >>"$D/build.log" 2>&1
echo "PGBIN=$D/18/bin PGSRC=$D/src"
