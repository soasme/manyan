---- MODULE CfgReplaceLib ----
CONSTANT Size
Tag == Size
Report == IF Tag = "inner" THEN "plain" ELSE "replaced"
====
