---- MODULE Functions ----
\* CommunityModules' operators of functions TLC computes in Java.
IsInjective(f) == FALSE
AntiFunction(f) == f
FoldFunctionOnSet(op(_, _), base, fun, indices) == base
====
