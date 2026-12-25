---- MODULE config_eof_arrow ----
CONSTANT Owls
VARIABLE lamp
Init == lamp = Owls
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
CONSTANT Owls <-
