---- MODULE config_empty_params ----
CONSTANT Drawer
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
CONSTANT Drawer() = 6
INIT Init
NEXT Next
