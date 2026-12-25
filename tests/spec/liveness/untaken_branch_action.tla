---- MODULE untaken_branch_action ----
\* semantics: P1 is TRUE: no formula of it has an action.
\* TLC: untaken_branch_action_tlc.
\* options: -strict
EXTENDS Naturals
VARIABLE x
S == x = 0 /\ [][x' = 1 - x]_x /\ WF_x(x' = 1 - x)
P0 == []<>(x = 1)
P1 == ~(IF FALSE THEN []FALSE ELSE FALSE)
====
SPECIFICATION S
PROPERTY P0 P1
