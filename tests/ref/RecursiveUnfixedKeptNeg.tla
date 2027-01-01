---- MODULE RecursiveUnfixedKeptNeg ----
\* As RecursiveUnfixedKeptBad with the claim negated by ~ : R(0) holds every number in each fixed point
\* ({x >= n} and Nat both solve R), 7 is found in it by 8 uses of the equation, and ~(7 \in R(0)) is FALSE.
EXTENDS Naturals
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}
ASSUME ~(7 \in R(0))
====
