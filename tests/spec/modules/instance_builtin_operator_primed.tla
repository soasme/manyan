---- MODULE instance_builtin_operator_primed ----
\* An instance's operator constant given a built-in operator through a
\* parameter is a call of it in an action too: bag' \subseteq {"k"} takes
\* bag' from each subset. (#849)
EXTENDS Naturals
VARIABLE bag
---- MODULE Gate ----
CONSTANT Test(_, _)
Allow(new, top) == Test(new, top)
====
Via(Rel(_, _)) == INSTANCE Gate WITH Test <- Rel
Boot == bag = {}
Move == Via(\subseteq)!Allow(bag', {"k"})
Empty == bag = {}
====
INIT Boot
NEXT Move
INVARIANT Empty
