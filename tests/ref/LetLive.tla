---- MODULE LetLive ----
\* The recount's probe T1: temporal formulas through an operator or a LET operator
\* applied to a state-level argument. P12 (`LET F(a) == a = 1 IN []<>F(x)`) was
\* reported open after the closure path of #1379 proved it; it is pinned here.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Lt(F, G) == F ~> G
Wf(a) == WF_x(a)
Sf(a) == SF_x(a)
P3 == Lt(x = 0, <>(x = 1))
P4 == Wf(Next)
P5 == Sf(Next)
P12 == LET F(a) == a = 1 IN []<>F(x)
P12Bad == LET F(a) == a = 1 IN <>[]F(x)
====
