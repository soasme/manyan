---- MODULE nul_byte_refused ----
\* A NUL byte between the configuration's tokens is a lexical error.
EXTENDS TLC
CONSTANT Greeting
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
Bad == lamp = "on"
====
