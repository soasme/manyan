---- MODULE io_serialize_unwritable ----
\* options: -allow-io
\* IOSerialize, compressed, to a path that cannot be written is an error that
\* says why (#1665): a value past a pipe's buffer had killed the check.
EXTENDS IOUtils, Integers
ASSUME IOSerialize([i \in 1..100000 |-> i], "/nonexistent/o", TRUE)
====
