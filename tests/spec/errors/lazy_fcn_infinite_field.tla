---- MODULE lazy_fcn_infinite_field ----
EXTENDS Naturals, TLC
VARIABLE d
B == [n \in STRING |-> 0]
Init == d = 0
Next == d' = B.title
====
INIT Init
NEXT Next
