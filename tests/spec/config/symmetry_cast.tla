---- MODULE symmetry_cast ----
\* A standard operator's Java method that fails in the SYMMETRY definition is
\* reported as it is, not as an unexpected exception (#1034).
EXTENDS Integers
VARIABLE x
Perms == 1 + "a"
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
SYMMETRY Perms
