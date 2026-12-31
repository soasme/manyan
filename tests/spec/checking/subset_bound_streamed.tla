---- MODULE subset_bound_streamed ----
\* \E over SUBSET S of more than 24 elements, too many subsets to make at
\* once, takes them one at a time in TLC's order, the generator's (Next)
\* and a formula's (Inv): the first subset is a successor, which violates
\* Inv (model-checker-hardening manyan-029).
\* seconds: 900
EXTENDS Integers
VARIABLE x
Init == x = TRUE
Next == \E s \in SUBSET (IF x THEN 1..25 ELSE {}) : s = {} /\ x' = FALSE
Inv == x /\ \E s \in SUBSET (1..30) : s = {}
====
INIT Init
NEXT Next
INVARIANT Inv
