---- MODULE InstNest ----
\* open:
\* An instance of a module with an instance: `sem_eq` asks `flatOk?` of the
\* whole module at once.
EXTENDS Naturals
VARIABLE x
V == INSTANCE InstNestN WITH y <- x
THEOREM Refines == V!NInit => x = 0
  BY DEF V!NInit, V!K!KInit
====
