---- MODULE RecursiveUnfixedNot ----
\* R is not monotone: p negates the recursive use, so no fixed point is
\* promised and `proof` leaves the assumption (unlike RecursiveUnfixed).
EXTENDS Naturals
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ ~(x \in R(n + 1))}
ASSUME 3 \in R(0)
====
