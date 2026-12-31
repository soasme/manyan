---- MODULE tlceval_infinite_strict ----
\* options: -strict
\* semantics: TLC.tla defines TLCEval(v) == v, so -strict keeps an infinite function
EXTENDS Naturals, TLC
ASSUME PrintT(ToString(TLCEval([n \in Nat |-> n])))
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
