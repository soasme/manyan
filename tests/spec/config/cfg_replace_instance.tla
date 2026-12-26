---- MODULE cfg_replace_instance ----
\* A replacement of a definition, Tag <- Size, is of the root's name: Report,
\* of the instanced module, still has its Tag. (#822)
CONSTANT Size
VARIABLE seen
INSTANCE ReplaceLib WITH Size <- "inner"
Init == seen = <<Report, Tag>>
Next == UNCHANGED seen
Kept == seen = <<"plain", "outer">>
====
CONSTANT Size = "outer"
CONSTANT Tag <- Size
INIT Init
NEXT Next
INVARIANT Kept
