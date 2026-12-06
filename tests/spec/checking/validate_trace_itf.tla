---- MODULE validate_trace_itf ----
\* options: -workers 2 -validateTrace trace.itf.json
\* A trace in ITF, as Apalache and Quint write it: its #set, #tup, #map
\* and #bigint are what they encode, and #meta is no variable. Each level's
\* states are apart from the others', so the state of the first level is
\* the third's too.
EXTENDS Integers, Sequences
VARIABLES q, f
Init == q = <<>> /\ f = [k \in {"a"} |-> 0]
Next == \/ q = <<>> /\ q' = <<{1, 2}>> /\ f' = [f EXCEPT !["a"] = -1]
        \/ q /= <<>> /\ q' = <<>> /\ f' = [k \in {"a"} |-> 0]
====
INIT Init
NEXT Next
