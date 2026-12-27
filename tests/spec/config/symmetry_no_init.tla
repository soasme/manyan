---- MODULE symmetry_no_init ----
\* A configuration with no INIT says so, and its SYMMETRY, here no set of
\* permutations, is not evaluated (#1033).
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
SYMMETRY Init
NEXT Next
