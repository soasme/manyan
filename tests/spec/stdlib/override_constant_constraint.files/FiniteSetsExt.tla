---- MODULE FiniteSetsExt ----
\* CommunityModules' FoldSet, which TLC computes in Java: its body, binding the
\* name of a variable, does not count for its level.
FoldSet(op(_, _), base, set) == CHOOSE x \in {base} : x = base
====
