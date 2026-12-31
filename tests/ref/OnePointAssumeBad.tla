---- MODULE OnePointAssumeBad ----
\* The assumption is FALSE: the only v that is N, 1, is not above 1.
EXTENDS Naturals
CONSTANT N
ASSUME \A v : v = N => v > 1
VARIABLE x
Init == x = 0
Next == x' = x
====
