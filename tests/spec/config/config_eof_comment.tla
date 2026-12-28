---- MODULE config_eof_comment ----
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
(* the night shift
