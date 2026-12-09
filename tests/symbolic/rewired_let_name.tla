---- MODULE rewired_let_name ----
\* A LET of a community module Apalache rewires, named as a variable of the
\* specification: Apalache replaces the module with its own, so the name
\* does not clash, as it does for a LET of a module of the specification
\* (apalache/Bug593). CommunityModules' Folds has LET x == choose(s).
\* apalache-mc check rewired_let_name.tla: NoError.
\* options: -length 2
EXTENDS Integers, Folds
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x \in 0..2
====
INIT Init
NEXT Next
INVARIANT Inv
