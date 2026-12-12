---- MODULE filter_compiled ----
\* A filter's predicate, of the state, tested for membership and
\* enumerated; one that is not a boolean, reported.
EXTENDS Naturals
VARIABLE x
K == 4
Small == {n \in 0..K : n % 2 = x % 2 /\ n <= x + 1}
Init == x \in {n \in 0..K : n % 3 = 0}
Next == x' \in Small \cup {(x + 1) % (K + 1)} /\ x' # x
Inv == x \in {n \in 0..K : n \div 2 <= 2} /\ Small \subseteq 0..K
Bad == x < 4 \/ 3 \in {n \in 0..K : IF n = 3 THEN n ELSE TRUE}
====

INIT Init
NEXT Next
INVARIANT Inv
INVARIANT Bad
