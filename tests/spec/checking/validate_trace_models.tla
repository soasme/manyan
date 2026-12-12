---- MODULE validate_trace_models ----
\* options: -validateTrace trace.itf.json
\* A string of the trace is a model value of that name where the spec has
\* one: in a #map, as its keys and its values, and in a #set, where the
\* state has no value to read it by; a string where the state has one.
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLES owner, held, name
Init == owner = <<>> /\ held = {} /\ name = "p1"
Next == \E p \in {p1, p2} :
          /\ owner' = (p :> 1) @@ owner
          /\ held' = held \cup {p}
          /\ name' = name
====
INIT Init
NEXT Next
CONSTANTS p1 = p1  p2 = p2
