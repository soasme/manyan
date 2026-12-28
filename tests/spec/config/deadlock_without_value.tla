---- MODULE deadlock_without_value ----
\* CHECK_DEADLOCK with no value.
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
CHECK_DEADLOCK
