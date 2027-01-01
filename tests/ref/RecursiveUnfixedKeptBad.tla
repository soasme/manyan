---- MODULE RecursiveUnfixedKeptBad ----
\* As RecursiveUnfixedKept without the guard n < 5: R(0) holds every number, so the assumption is FALSE. R has
\* no unique fixed point ({x >= n} and Nat both solve it), yet each has 7 in R(0): 7 \in R(7) \subseteq R(6)
\* ... \subseteq R(0), 8 uses of the equation, and `proof` proves the assumption FALSE.
EXTENDS Naturals
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}
ASSUME 7 \notin R(0)
====
