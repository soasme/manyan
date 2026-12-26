---- MODULE module_bracket_left_open ----
\* A replacement's [Module] that is never closed.
CONSTANT Owls
VARIABLE lamp
Init == lamp = Owls
Next == UNCHANGED lamp
====
CONSTANT Owls <- [Barn Perch
INIT Init
NEXT Next
