---- MODULE tlcget_operator_argument ----
\* semantics: TLCGet("level") is the state's level however TLCGet is reached,
\* so C is violated in the third state; TLC's level of a definition leaves out
\* what an operator argument reads, takes E, K, f and C for constants and
\* computes them once, at level 1. As TLC: tlcget_operator_argument_tlc (#1086).
\* options: -strict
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
