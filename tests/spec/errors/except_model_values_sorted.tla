---- MODULE except_model_values_sorted ----
EXTENDS Integers, Sequences, TLC, TLCExt
\* A model value of another type sought in a sorted function of 32 or more:
\* TLC searches by halves (#1460).
VARIABLE v
Other == TLCModelValue("B_z")
Keys == {TLCModelValue("A_" \o ToString(n)) : n \in 0..63}
Init == v = [k \in Keys |-> ToString(k)]
Next == UNCHANGED v
Inv == v = [v EXCEPT ![Other] = 42]
====
INIT Init
NEXT Next
INVARIANT Inv
