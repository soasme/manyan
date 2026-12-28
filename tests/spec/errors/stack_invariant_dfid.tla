\* options: -dfid 100 -workers 1
---- MODULE stack_invariant_dfid ----
\* A StackOverflowError in an invariant on a successor (#857).
EXTENDS Naturals, TLC
VARIABLE x
RECURSIVE F(_)
F(n) == F(n+1)
I == x = 0
N == x' = 1
Inv == x = 0 \/ F(x)
====
INIT I
NEXT N
INVARIANT Inv
