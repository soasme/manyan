---- MODULE instance_box_invariant_param ----
(* []H(0)!Inv, H taking parameters, keeps the property's name, as TLC *)
EXTENDS Naturals
VARIABLE x
---- MODULE A ----
EXTENDS Naturals
VARIABLE a
Inv == a < 2
====
Init == x = 0
Next == x < 3 /\ x' = x + 1
H(d) == INSTANCE A WITH a <- x + d
P == [](H(0)!Inv)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
PROPERTY P
