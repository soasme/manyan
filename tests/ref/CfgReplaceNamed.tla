---- MODULE CfgReplaceNamed ----
\* As CfgReplaceInstance, the instance named: `Tag <- Size` changes the root's
\* Tag, not I!Tag, nor the I!Report that reads it. Not checked against TLC.
VARIABLE seen
CONSTANT Size
I == INSTANCE CfgReplaceLib WITH Size <- "inner"
Tag == "root"
Init == seen = <<I!Report, I!Tag, Tag>>
Next == UNCHANGED seen
Kept == seen = <<"plain", "inner", "outer">>
====
