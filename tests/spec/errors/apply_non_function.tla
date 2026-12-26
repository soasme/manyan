---- MODULE apply_non_function ----
\* TLC refuses to apply a non-function before it evaluates the argument. (#851)
EXTENDS Naturals, TLC
VARIABLE a
I == a = [i \in {4} |-> 0]
N == a' = a /\ (7[Assert(FALSE, "key")] = 0)
====
INIT I
NEXT N
CHECK_DEADLOCK FALSE
