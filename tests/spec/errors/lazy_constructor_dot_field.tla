---- MODULE lazy_constructor_dot_field ----
\* (warpspec-003) As TLC: selecting a record's field with .a evaluates its
\* other fields, so a function constructor there with an undefined body is
\* an error, where ["a"] leaves it unevaluated (lazy_constructor_unapplied).
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' \in [a |-> {x + 1}, b |-> [t \in BOOLEAN |-> (1 :> 1)[2]]].a
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
