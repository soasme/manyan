---- MODULE Subsets ----
\* The subsets of 1..20, a level for each size: the middle ones of over
\* 100,000 states, the most new states in a level of a claim table of 2^12.
EXTENDS Naturals
VARIABLE x
Init == x = {}
Next == \E i \in 1..20 : i \notin x /\ x' = x \cup {i}
====
