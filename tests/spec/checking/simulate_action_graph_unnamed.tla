---- MODULE simulate_action_graph_unnamed ----
\* Under a SPECIFICATION that names neither part, each vertex is its
\* expression's location, and steps into the initial predicate are dotted.
\* A named initial predicate's part is filled (#1280).
\* options: -simulate stats=basic,num=3 -seed 7 -depth 5
EXTENDS Naturals
VARIABLES x, y
I1 == x \in {0, 1}
Spec == I1 /\ y = 0 /\ [][x' = 1 - x /\ y' = y]_<<x, y>>
====
SPECIFICATION Spec
