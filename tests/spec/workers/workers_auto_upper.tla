---- MODULE workers_auto_upper ----
\* -workers takes AUTO in any case, as TLC.
\* options: -workers AUTO
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
