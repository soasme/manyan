\* options: -simulate num=20 -depth 5 -seed 26 -aril 0
\* Under a VIEW, a behavior's liveness conditions are drawn once, by the
\* check of each position's state.
---- MODULE simulate_liveness_draws_view ----
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Up == x < 2 /\ x' = x + 1 /\ y' \in 0..1
Down == x > 0 /\ x' = x - 1 /\ UNCHANGED y
Flip == y' = 1 - y /\ UNCHANGED x
Spec == Init /\ [][Up \/ Down \/ Flip]_<<x, y>>
Seen == y
Often == []<>(RandomElement({TRUE, FALSE}) \/ x # 2)
====
SPECIFICATION Spec
VIEW Seen
PROPERTY Often
CHECK_DEADLOCK FALSE
