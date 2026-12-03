---- MODULE successor_table_self ----
\* TLC puts a state into its table of successors after them, for the
\* stuttering step, and a full table grows there even where a step to the
\* state itself put it before: (2, 0)'s eight successors, one itself, are
\* in a table of 33 slots, which orders the counterexample's cycle.
\* options: -fp 23
EXTENDS Naturals
VARIABLES s, t
vars == <<s, t>>
Steps == <<<<{}, {3, 4}, {4}, {}>>, <<{}, {}, {}, {4}>>, <<{2}, {1, 2}, {}, {}>>>>
A(i) == s' \in Steps[i][s] /\ t' \in {0, 1}
Init == s = 2 /\ t = 0
Spec == Init /\ [][\E i \in 1..3 : A(i)]_vars /\ SF_t(\E i \in 1..3 : A(i))
P == SF_vars(A(1))
====
SPECIFICATION Spec
PROPERTY P
