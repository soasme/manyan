---- MODULE simulate_action_graph ----
\* -simulate stats=basic writes the graph of actions: the calls of A one
\* vertex, the unnamed disjunct named Next, an edge dotted where no behavior
\* took the step, none into the initial predicate (#1280).
\* options: -simulate stats=basic,num=20 -seed 7 -depth 10
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y \in {0, 1}
A(p) == x < 4 /\ x' = x + p /\ y' = y
B == y' = 1 - y /\ x' = x
Never == x > 9 /\ x' = 0 /\ y' = y
Next == (\E p \in {1, 2} : A(p)) \/ B \/ Never \/ (x' = 0 /\ y' = y)
====
INIT Init
NEXT Next
