---- MODULE constraint_long_constant ----
\* TLC writes the value in one line, however long (#1032).
EXTENDS TLC
P == Permutations({1, 2, 3, 4})
====
CONSTRAINT P
