---- MODULE tlcget_operator_argument_tlc ----
\* A definition reading TLCGet through an operator argument is a constant to
\* TLC, computed once, at level 1 (#1086). -strict: tlcget_operator_argument.
EXTENDS TLC, Naturals, Sequences
VARIABLES x, y
Ap(F(_)) == F("level")
E == Ap(TLCGet)
K == SelectSeq(<<1, 2, 3>>, LAMBDA v : v <= TLCGet("level"))
f[n \in {1}] == Ap(TLCGet)
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = E
Spec == Init /\ [][Next]_<<x, y>>
P == PrintT(<<x, y, E, Len(K), f[1], Ap(TLCGet)>>)
C == Ap(TLCGet) < 3
====
SPECIFICATION Spec
INVARIANT P C
CHECK_DEADLOCK FALSE
