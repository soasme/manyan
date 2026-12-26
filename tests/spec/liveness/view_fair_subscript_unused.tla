---- MODULE view_fair_subscript_unused ----
\* A step failing only in a subscript TLC never evaluates, WF's action not
\* being enabled, fails no check under a VIEW (#798).
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = 1
Next == s' \in {1, 2}
Spec == Init /\ [][Next]_s /\ WF_(Head(<<>>))(s' = 3 /\ s = 2)
P == <>(s = 5)
V == s > 9
====
SPECIFICATION Spec
PROPERTY P
VIEW V
CHECK_DEADLOCK FALSE
