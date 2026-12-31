---- MODULE tlceval_infinite_union ----
EXTENDS Integers, TLC
ASSUME PrintT(TLCEval(Int \cup {1}) = {})
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
