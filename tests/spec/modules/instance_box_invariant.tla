---- MODULE instance_box_invariant ----
(* []N under PROPERTY is an invariant named N, an instance's I!N too *)
EXTENDS Naturals
VARIABLE x
---- MODULE A ----
EXTENDS Naturals
VARIABLE a
Inv == a < 2
====
Init == x = 0
Next == x < 3 /\ x' = x + 1
H == INSTANCE A WITH a <- x
P == [](H!Inv)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
PROPERTY P
