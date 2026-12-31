---- MODULE RecursiveUnfixedFcn ----
\* A recursive operator whose value is a function formed from elements: no
\* finite expansion fixes F(0), and no fixed point is shown, so manyan-sem
\* answers unknown, though F(0)[3] is found by expanding F(1), F(2), F(3).
EXTENDS Naturals
RECURSIVE F(_)
F(n) == [x \in Nat |-> IF x = n THEN 0 ELSE F(n + 1)[x]]
ASSUME F(0)[3] = 0
====
