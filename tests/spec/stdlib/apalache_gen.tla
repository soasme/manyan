---- MODULE apalache_gen ----
\* Gen is the empty set here, as TLC reads Apalache's module, and Apalache's is any value of its
\* type: the verdict is given, and a warning says it may not hold there.
EXTENDS Apalache
VARIABLE x
Init == x \in Gen(3) \cup {0}
Next == UNCHANGED x
Inv == x = 0
====
INIT Init
NEXT Next
INVARIANT Inv
