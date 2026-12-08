---- MODULE funset_among_sets ----
\* (apalache-bmc-006) A variable chosen from sets one of which is a set
\* of functions, [S -> T]: two initial states, as Apalache finds them when
\* the set of functions comes second.
\* options: -length 1
VARIABLE
    \* @type: Set(Bool -> Bool);
    x
Init == x \in { {[b \in {TRUE} |-> TRUE]}, [BOOLEAN -> BOOLEAN] }
Next == UNCHANGED x
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
