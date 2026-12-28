\* A function that reads TLCGet is computed where applied, not as a constant (#1088).
---- MODULE function_reads_level ----
EXTENDS TLC, Naturals
VARIABLE x
---- MODULE Sub ----
EXTENDS TLC
p[n \in {1}] == TLCGet("level")
====
I == INSTANCE Sub
f[n \in {1}] == TLCGet("level")
g[n \in {TLCGet("level")}] == n
h == f[1]
Init == x = 0
Next == x < 4 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == PrintT(<<x, f[1], h, f, DOMAIN g, I!p[1]>>)
C == f[1] < 3
====
SPECIFICATION Spec
INVARIANT P C
CHECK_DEADLOCK FALSE
