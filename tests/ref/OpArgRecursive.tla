---- MODULE OpArgRecursive ----
\* A recursive operator passed as an argument: Ap applies its operator
\* parameter to v, and g is the fixed point its definition has.
EXTENDS Naturals
RECURSIVE g(_)
g(k) == IF k = 0 THEN 1 ELSE 2 * g(k - 1)
Ap(Op(_), v) == Op(v)
ASSUME Ap(g, 3) = 8
====
