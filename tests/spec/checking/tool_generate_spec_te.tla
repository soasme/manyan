---- MODULE tool_generate_spec_te ----
\* -tool writes no trace spec, but with -generateSpecTE, as TLC.
\* options: -tool -workers 1 -generateSpecTE
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
====
INIT Init
NEXT Next
INVARIANT Inv
