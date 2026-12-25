---- MODULE view_hidden_tautology ----
\* options: -fp 109
\* a tautology holds: under this VIEW TLC's node of the
\* successor is evaluated as that successor. (#356)
EXTENDS Naturals
VARIABLE s
Succ == <<{2, 3}, {1}, {}>>
Init == s \in {2, 3}
Next == s' \in Succ[s]
Spec == Init /\ [][Next]_<<s>>
P == (((s \in {1, 3}) ~> (TRUE)) ~> (FALSE)) ~> ((s * 1) \in {})
V == s \in {1, 2, 3}
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
VIEW V
