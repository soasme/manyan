---- MODULE generate_action_graph ----
\* -generate writes it too (#1280).
\* options: -generate stats=basic,num=5 -seed 7 -depth 6
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x' = (x + 1) % 3
Down == x' = (x + 2) % 3
Next == Up \/ Down
====
INIT Init
NEXT Next
