---- MODULE lazy_constructor_unapplied ----
\* (warpspec-003) As TLC: a function constructor in a tuple, or in a record
\* selected by ["a"], that nothing applies is never evaluated, so its
\* undefined body is no error, nor an operator argument only it reads.
EXTENDS Integers, TLC
VARIABLE x
Op(v, p) == x' \in [a |-> {v}, b |-> [t \in BOOLEAN |-> p]]["a"]
Init == x = 0
Next == x < 2 /\ \/ x' = <<x + 1, [t \in BOOLEAN |-> (1 :> 1)[2]]>>[1]
                 \/ x' \in [a |-> {x + 1}, b |-> [t \in BOOLEAN |-> (1 :> 1)[2]]]["a"]
                 \/ Op(x + 1, (1 :> 1)[2])
Inv == DOMAIN <<x, [t \in BOOLEAN |-> (1 :> 1)[2]]>>[2] = BOOLEAN
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
