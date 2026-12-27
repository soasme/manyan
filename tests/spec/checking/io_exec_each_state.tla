---- MODULE io_exec_each_state ----
\* TLC never keeps what IOExec gives: the program runs where each state
\* reads it, here to count its runs (#1305).
\* options: -allow-io
EXTENDS TLC, Naturals, IOUtils
VARIABLE x
Runs == IOExec(<<"sh", "-c", "echo run >> runs; grep -c run runs">>).stdout
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == PrintT(<<x, Runs>>)
====
SPECIFICATION Spec
INVARIANT P
CHECK_DEADLOCK FALSE
