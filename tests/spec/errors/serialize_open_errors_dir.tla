---- MODULE serialize_open_errors_dir ----
\* options: -allow-io
\* needs: fork
\* Serialize to a directory: the error is Java's, which on Windows is another
\* (AccessDeniedException), so native Windows, which cannot fork, leaves it out.
EXTENDS IOUtils, TLC, Naturals, Sequences
W(f, o) == Serialize("x", f, [format |-> "TXT", charset |-> "UTF-8", openOptions |-> o]).stderr
ASSUME PrintT(W("dir", <<"WRITE">>))
====
