---- MODULE nested_module_location ----
\* A location in a nested module names the file's module, as TLC (#1096).
EXTENDS Naturals
VARIABLE n
---- MODULE nested_module_location_abs ----
VARIABLE x
Spec == x = 0 /\ [][x' = x + 1]_x
====
A == INSTANCE nested_module_location_abs WITH x <- n
Init == n = 0
Next == n < 2 /\ n' = n + 2
Refines == A!Spec
====
INIT Init
NEXT Next
PROPERTY Refines
CHECK_DEADLOCK FALSE
