---- MODULE stuttering_instance_spec_base ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x < 2 /\ x' = x + 1]_x /\ TRUE
P == (x = 0) ~> (x = 9)
====
