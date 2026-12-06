---- MODULE function_order ----
\* TLC orders functions and records of as many arguments by their domains
\* first, then their values; as CHOOSE takes the least.
EXTENDS Naturals, TLC
VARIABLE m
ASSUME PrintT({[a |-> 2, b |-> 1], [a |-> 1, c |-> 1]})
ASSUME PrintT({(1 :> 2 @@ 2 :> 1), (1 :> 1 @@ 3 :> 1)})
ASSUME PrintT(CHOOSE r \in {[type |-> "b", x |-> 1], [type |-> "a", y |-> 1]} : TRUE)
Init == m = {}
Next == m' = m \cup {[type |-> "b", x |-> 1], [type |-> "a", y |-> 1]}
Inv == m = {}
====
INIT Init
NEXT Next
INVARIANT Inv
