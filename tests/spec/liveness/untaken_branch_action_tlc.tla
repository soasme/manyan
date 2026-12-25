---- MODULE untaken_branch_action_tlc ----
\* ~ translates its operand, a constant FALSE, so TLC takes the level bound
\* of the whole, which counts the branch the guard leaves: an action.
\* (soasme/manyan#222)
EXTENDS Naturals
VARIABLE x
S == x = 0 /\ [][x' = 1 - x]_x /\ WF_x(x' = 1 - x)
P0 == []<>(x = 1)
P1 == ~(IF FALSE THEN []FALSE ELSE FALSE)
====
SPECIFICATION S
PROPERTY P0 P1
