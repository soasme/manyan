---- MODULE CfgReplaceInstance ----
\* An unscoped replacement, `Tag <- Size`, changes the root's references to Tag,
\* not the instanced module's own: Report still reads its Tag. As TLC a121004
\* (tests/spec config/cfg_replace_instance): no error, Kept holds.
VARIABLE seen
CONSTANT Size
INSTANCE CfgReplaceLib WITH Size <- "inner"
Init == seen = <<Report, Tag>>
Next == UNCHANGED seen
Kept == seen = <<"plain", "outer">>
====
