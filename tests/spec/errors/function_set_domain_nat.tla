---- MODULE function_set_domain_nat ----
EXTENDS Naturals
VARIABLE scores
Init == scores = <<30, 45, 60>>
Next == UNCHANGED scores
Typed == scores \in [1..3 -> Nat] /\ scores \in [Nat -> Nat]
====
INIT Init
NEXT Next
INVARIANT Typed
