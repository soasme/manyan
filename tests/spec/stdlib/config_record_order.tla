\* The fields of TLCGet("config") come in TLC's order where the spec names none of them first.
---- MODULE config_record_order ----
EXTENDS TLC, TLCExt
ASSUME PrintT(DOMAIN TLCGet("config"))
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
