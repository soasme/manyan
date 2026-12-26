\* A failed Assert under SYMMETRY with a liveness property, on a state the
\* step reached by swapping the model values: the behavior follows, exit 14.
---- MODULE symmetry_assert_flip ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES who, n
Swap == Permutations({a, b})
Other == CHOOSE v \in {a, b} : v # who
Init == who \in {a, b} /\ n = 0
Walk == n' = (n + 1) % 3 /\ who' = who /\ Assert(who # b \/ n # 2, "b got to 2")
Turn == n' = (n + 1) % 3 /\ who' = (IF n = 2 THEN Other ELSE who)
Next == Walk \/ Turn
Spec == Init /\ [][Next]_<<who, n>>
Settles == (who = b) ~> (who = a)
====
CONSTANTS a = a  b = b
SPECIFICATION Spec
SYMMETRY Swap
PROPERTY Settles
