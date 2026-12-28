---- MODULE nul_byte_in_string ----
\* A NUL byte in a string of the configuration is not the byte 0x01.
EXTENDS TLC
CONSTANT G, H
VARIABLE x
ASSUME PrintT(G = H)
Init == x = 0
Next == FALSE /\ x' = x
====
