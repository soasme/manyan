---- MODULE stack_next ----
\* A StackOverflowError in Next, with the behavior to the state (#226).
EXTENDS Naturals, TLC
VARIABLE x
RECURSIVE F(_)
F(n) == F(n)+1
I == x = 0
N == x' = F(x)
====
INIT I
NEXT N
