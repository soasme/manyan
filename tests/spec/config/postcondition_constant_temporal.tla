\* After a temporal violation TLC fails on a postcondition it cannot use, an unexpected exception (exit 1).
---- MODULE postcondition_constant_temporal ----
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == <>(x = 1)
Post == FALSE
====
SPECIFICATION Spec
PROPERTY Prop
POSTCONDITION Post
