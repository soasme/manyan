---- MODULE stack_replaced_constant ----
\* TLC evaluates a constant replaced by a definition as it starts, and stops
\* at its StackOverflowError, though nothing uses it (#857).
EXTENDS Naturals, TLC
CONSTANT K
VARIABLE a
RECURSIVE F(_)
F(n) == F(n+1)
D == F(0)
I == a = 0
N == a' = a
====
CONSTANT K <- D
INIT I
NEXT N
