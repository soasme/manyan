---- MODULE string_escape_refused ----
\* TLC takes no escape sequence in a configuration string.
EXTENDS TLC
CONSTANT Greeting
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
Bad == lamp = "on"
====
