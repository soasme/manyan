---- MODULE constant_without_equals ----
\* A constant given no = or <- before the next keyword.
CONSTANT Drawer
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
CONSTANT Drawer 6
INIT Init
NEXT Next
