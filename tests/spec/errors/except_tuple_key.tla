---- MODULE except_tuple_key ----
\* EXCEPT on <<>> at a key that is not an integer (tlx's EmptyMapExcept).
\* semantics: [<<>> EXCEPT !["m"] = 2] is <<>>, as DOMAIN <<>> is empty:
\* the warning for a missing key, as TLC gives for [i \in {} |-> 0], the
\* same value. TLC fails on the tuple <<>> ("Attempted to access tuple at
\* a non integral index").
\* options: -strict
EXTENDS Naturals, TLC
VARIABLE rec
Init == rec = ("m" :> 0)
Drop == rec' = <<>>
Update == rec' = [rec EXCEPT !["m"] = 2]
Next == Drop \/ Update
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
