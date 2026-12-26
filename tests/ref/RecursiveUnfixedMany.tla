---- MODULE RecursiveUnfixedMany ----
\* A recursive set of two parameters that only grows: /\, \/, \E and \in
\* use R positively, and `proof` proves what ref's finite evaluation finds
\* (the assumptions) in every fixed point.
EXTENDS Naturals
RECURSIVE G(_, _)
G(n, k) == {x \in Nat : (x = n /\ k > 0) \/ (\E d \in {1, 2} : x \in G(n + d, k))}
ASSUME 5 \in G(0, 1)
ASSUME 2 \in G(0, 1) /\ 3 \in G(1, 7)
ASSUME 4 \in G(4, 1)
====
