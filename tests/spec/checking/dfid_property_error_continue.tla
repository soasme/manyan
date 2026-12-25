---- MODULE dfid_property_error_continue ----
\* -dfid -continue: an action property that fails to evaluate is the run's error, exit 255.
\* options: -dfid 5 -continue -deadlock -workers 1
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
P == [][1 \div (2 - x) > -5]_x
====
INIT Init
NEXT Next
PROPERTY P
