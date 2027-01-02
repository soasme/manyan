---- MODULE lower_eval_kept_bad ----
\* As lower_eval_kept, with an invariant that fails on a state whose history
\* holds two records of the object 3: the trace is the engine's.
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
Inv == \A o \in Obj : Cardinality(Seen \cap Of(o)) < 2 \/ o < 3
Ok == \A o \in Obj : Seen \cap Of(o) \subseteq Of(o) /\ Cardinality(Seen \cap Of(o)) <= Len(h)
====

INIT Init
CONSTRAINT Bound
NEXT Next
INVARIANT TypeOK
INVARIANT Inv
INVARIANT Ok
CONSTANTS Obj = {1, 2, 3} Val = {1, 2}
