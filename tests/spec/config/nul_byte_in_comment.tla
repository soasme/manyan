---- MODULE nul_byte_in_comment ----
\* A NUL byte in a comment ends neither the comment nor the configuration.
EXTENDS TLC
CONSTANT Greeting
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
Bad == lamp = "on"
====
