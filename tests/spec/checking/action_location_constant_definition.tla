---- MODULE action_location_constant_definition ----
\* As TLC, which has its value already, a constant definition used as an
\* action is located where it is used. (#863)
EXTENDS Integers
VARIABLE dial
Init == dial = 5
Idle == TRUE
Keep == dial' = dial
Next == \/ Idle
        \/ Keep
        \/ Idle
        \/ Idle
====
INIT Init
NEXT Next
