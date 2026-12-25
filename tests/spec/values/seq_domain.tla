---- MODULE seq_domain ----
\* TLC compares two Seq(S) by their sets, so one is found in a function's
\* domain without being enumerated. (soasme/manyan#518)
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == /\ Seq({1}) \in DOMAIN ((Seq({1})) :> x)
       /\ (Seq({1}) :> x)[Seq({1})] = x
       /\ Seq({2}) \in DOMAIN [e \in {Seq({1}), Seq({2})} |-> x]
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
