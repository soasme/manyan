\* As symmetry_assert_flip, with an evaluation error on the swapped state:
\* reported with the behavior to the last state found, not the one it
\* failed on, and TLC's exit status for an exception.
---- MODULE symmetry_variant_error ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES who, n
Swap == Permutations({a, b})
Other == CHOOSE v \in {a, b} : v # who
F == [i \in {0} |-> 0]
Init == who \in {a, b} /\ n = 0
Walk == n' = (n + 1) % 5 /\ who' = who /\ (IF who = b /\ n = 2 THEN F[n] = 0 ELSE TRUE)
Turn == n' = (n + 1) % 5 /\ who' = (IF n = 4 THEN Other ELSE who)
Next == Walk \/ Turn
Spec == Init /\ [][Next]_<<who, n>>
Settles == (who = b) ~> (who = a)
====
CONSTANTS a = a  b = b
SPECIFICATION Spec
SYMMETRY Swap
PROPERTY Settles
