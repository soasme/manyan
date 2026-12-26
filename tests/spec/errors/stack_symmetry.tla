---- MODULE stack_symmetry ----
\* A StackOverflowError in SYMMETRY is not wrapped as an exception (#857).
EXTENDS Naturals, TLC
VARIABLE a
RECURSIVE F(_)
F(n) == F(n+1)
Sy == F(0)
I == a = 0
N == a' = a
====
SYMMETRY Sy
INIT I
NEXT N
