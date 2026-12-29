---- MODULE lazy_fcn_filtered_field ----
EXTENDS Naturals, TLC
VARIABLE d
B == [n \in {s \in STRING : TRUE} |-> 0]
Init == d = 0
Next == d' = B.title
====
INIT Init
NEXT Next
