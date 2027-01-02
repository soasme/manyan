---- MODULE NoNextCons ----
EXTENDS Naturals
\* No next-state action, and every initial state is outside the constraint:
\* TLC finds no distinct state and no error, as for no initial state.
VARIABLE x
Init == x \in {0, 1}
Spec == Init
Cons == x > 5
====
