---- MODULE let_in_init_redone ----
\* As Init's states are computed, a LET's name is evaluated at each use. (#843)
EXTENDS Naturals, TLC
VARIABLE a
I == LET r == RandomElement(1..1000000) IN a = <<r, r>> /\ PrintT(<<a, r>>)
N == a' = a
====
INIT I
NEXT N
