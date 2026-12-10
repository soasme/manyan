---- MODULE view_counterexample_rebuilt ----
\* Under a VIEW a counterexample's states are rebuilt each from the one
\* before, as TLC's: the state x = 2 is first found by Jump, with last =
\* "jump", but the counterexample reaches it by Up, with last = "up".
EXTENDS Naturals
VARIABLES x, last
vars == <<x, last>>
Init == x = 0 /\ last = "init"
Jump == x = 0 /\ x' = 2 /\ last' = "jump"
Up == x < 2 /\ x' = x + 1 /\ last' = "up"
Next == Jump \/ Up
Spec == Init /\ [][Next]_vars /\ WF_vars(Up)
V == x
Live == (x = 1) ~> (x = 3)
====
SPECIFICATION Spec
VIEW V
PROPERTY Live
CHECK_DEADLOCK FALSE
