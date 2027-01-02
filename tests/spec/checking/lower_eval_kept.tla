---- MODULE lower_eval_kept ----
\* Lowered invariants leave some expressions to the engine. One that reads the
\* history alone is computed once for a state, whatever the loop around it,
\* and one that reads the name of a loop over a constant set once for each
\* element. A state's history is not the next state's: what is kept must not
\* outlive the state it was computed for.
\* lowered: none given up
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Obj, Val
VARIABLE h
Init == h = <<>>
Next == \E o \in Obj, v \in Val, k \in {"r", "w"} : h' = Append(h, [op |-> k, obj |-> o, val |-> v])
TypeOK == h \in Seq([op : {"r", "w"}, obj : Obj, val : Val])
Bound == Len(h) <= 3
Seen == {h[i] : i \in DOMAIN h}
Of(o) == {e \in [op : {"w"}, obj : {o}, val : Val] : TRUE}
Inv == \A o \in Obj : Seen \cap Of(o) \subseteq Of(o) /\ Cardinality(Seen \cap Of(o)) <= Len(h)
====

INIT Init
CONSTRAINT Bound
NEXT Next
INVARIANT TypeOK
INVARIANT Inv
CONSTANTS Obj = {1, 2, 3} Val = {1, 2}
CHECK_DEADLOCK FALSE
