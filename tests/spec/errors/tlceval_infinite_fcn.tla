---- MODULE tlceval_infinite_fcn ----
EXTENDS Naturals, TLC
ASSUME PrintT(ToString(TLCEval([n \in Nat |-> n])))
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
