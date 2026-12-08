---- MODULE fcnset_computed_empty ----
\* (apalache-bmc-017, apalache-bmc-018) [D -> R] for a D computed empty is
\* {<<>>}, whatever R, so there is an initial state; for a D not empty and
\* an R computed empty it is {}, so step never becomes 5.
\* options: -length 2 -deadlock
EXTENDS Integers, Apalache
VARIABLES
    \* @type: (Int -> Int);
    fn,
    \* @type: Int;
    step
\* @type: (Set(Str), Int) => Set(Str);
Keep(acc, x) == acc
Init == fn \in [{x \in {1} : FALSE} -> {}] /\ step = 0
Next == /\ \/ \E g \in [{"a"} -> ApaFoldSet(Keep, {}, {})] : step' = 5
           \/ step' = step + 1
        /\ UNCHANGED fn
NotFive == step # 5
Short == step < 2
====
INIT Init
NEXT Next
INVARIANT NotFive Short
