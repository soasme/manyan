---- MODULE config_eof_value ----
CONSTANT Owls
VARIABLE lamp
Init == lamp = Owls
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
CONSTANT Owls =
