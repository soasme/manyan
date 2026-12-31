---- MODULE RecursiveUnfixedKeptBad ----
\* As RecursiveUnfixedKept without the guard n < 5: R(0) holds every number, R has no finite
\* expansion that leaves 7 out, and the assumption is not proved.
EXTENDS Naturals
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}
ASSUME 7 \notin R(0)
====
