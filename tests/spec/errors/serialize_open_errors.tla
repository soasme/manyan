---- MODULE serialize_open_errors ----
\* options: -allow-io
\* Serialize's error names Java's exception, as TLC's does (#1686).
EXTENDS IOUtils, TLC, Naturals, Sequences
W(f, o) == Serialize("x", f, [format |-> "TXT", charset |-> "UTF-8", openOptions |-> o]).stderr
ASSUME PrintT(W("/nonexistent/o", <<"WRITE", "CREATE">>))
ASSUME PrintT(W("ex", <<"WRITE", "CREATE_NEW">>))
ASSUME PrintT(W("dir", <<"WRITE">>))
ASSUME PrintT(W("none", <<"WRITE">>))
====
