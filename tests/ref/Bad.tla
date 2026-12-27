---- MODULE Bad ----
\* A violated invariant over a function whose values are sets, Sub == [i \in Nat |-> SUBSET {i}], that ref keeps
\* unevaluated: Bad is proved violated (model_invariant_violated_lazyF), Good holds.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Sub == [i \in Nat |-> SUBSET {i}]
Bad == Sub[n] # SUBSET {n}
Good == n \in DOMAIN Sub
====
