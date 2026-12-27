---- MODULE dump_unnamed_action ----
\* options: -dump dot,actionlabels graph
\* A next-state relation written in the specification formula itself has no
\* name: its steps are labelled UnnamedAction.
EXTENDS Naturals
VARIABLE n
Spec == n = 0 /\ [][n < 2 /\ n' = n + 1]_n
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
