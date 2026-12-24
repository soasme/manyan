---- MODULE replaced_specification ----
\* SPECIFICATION names a definition the configuration replaces: the
\* replacement is the specification.
EXTENDS Naturals
VARIABLE lamp
Dark == lamp = "off" /\ [][lamp' = "off"]_lamp
Glow == lamp = "on" /\ [][lamp' = "on"]_lamp
Lit == lamp = "on"
====
CONSTANT Dark <- Glow
SPECIFICATION Dark
INVARIANT Lit
CHECK_DEADLOCK FALSE
