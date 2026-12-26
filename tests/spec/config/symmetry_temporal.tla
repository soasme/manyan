---- MODULE symmetry_temporal ----
\* An error TLC words itself, as of a temporal formula, is not wrapped as an
\* unexpected exception (#1034).
VARIABLE x
A == x = 0
Prop == <>A
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
SYMMETRY Prop
