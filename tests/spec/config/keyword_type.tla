---- MODULE keyword_type ----
\* TYPE is no longer a keyword of a configuration.
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
TYPE Init
