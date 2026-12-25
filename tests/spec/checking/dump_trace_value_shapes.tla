---- MODULE dump_trace_value_shapes ----
\* -dumpTrace json and tla of a counterexample holding each shape of value:
\* functions whose domain is or is not 1..n or a set of strings, model
\* values, empty values, strings that need escaping and the ends of TLC's
\* integers.
\* options: -dumpTrace json shapes.json -dumpTrace tla shapes.tla
EXTENDS Integers, Sequences
CONSTANT Nodes
VARIABLES gapped, offset, pairs, flags, selves, blanks, text, limits, forest, turn
vars == <<gapped, offset, pairs, flags, selves, blanks, text, limits, forest, turn>>
Init == /\ gapped = [i \in {3, 7} |-> -i]
        /\ offset = [i \in 0..2 |-> i]
        /\ pairs = [p \in {<<1, "u">>} |-> TRUE]
        /\ flags = [b \in BOOLEAN |-> ~b]
        /\ selves = [n \in Nodes |-> n]
        /\ blanks = <<{}, <<>>, [i \in {} |-> i], "">>
        /\ text = "q\"b\\n\n\tz"
        /\ limits = {-2147483647 - 1, 2147483647}
        /\ forest = {[tag |-> "leaf", kids |-> <<>>], [tag |-> "node", kids |-> <<{<<2, 3>>}>>]}
        /\ turn = 0
Next == /\ turn = 0
        /\ turn' = 1
        /\ UNCHANGED <<gapped, offset, pairs, flags, selves, blanks, text, limits, forest>>
Inv == turn = 0
====
CONSTANT Nodes = {n1, n2}
INIT Init
NEXT Next
INVARIANT Inv
