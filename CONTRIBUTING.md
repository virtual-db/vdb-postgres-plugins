# Contributing to vdb-postgres-plugins

> [!IMPORTANT]
> ### Public Contributions Are Not Yet Open
>
> VirtualDB is not currently accepting public pull requests. Please open an issue instead.

## What belongs here

Only the C code that PostgreSQL loads and the scripts that build it. A rule about which row counts belongs in `vdb-core`, never here.

The code started as the spikes of the Postgres plan and was carried into the product; the tests that hold it to PostgreSQL's behaviour are in `vdb-postgres/tests`.
