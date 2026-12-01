---- MODULE always_false_leads_to ----
\* When []b never holds, tableau consistency short-circuits on b before
\* evaluating the consequent Q of []b ~> Q and []b => Q (manyan-017).
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLES x, b
Init == x = 0 /\ b = FALSE
Next == x < 2 /\ x' = x + 1 /\ b' = FALSE
Spec == Init /\ [][Next]_<<x, b>>
P1 == []b ~> (Head(<<>>) = x)
P2 == []b ~> [](Head(<<>>) = x)
P3 == []b ~> <>(Head(<<>>) = x)
P4 == []b ~> [](x = 0 \/ Head(<<>>) = x)
P5 == []b => [](Head(<<>>) = x)
P6 == []b => <>(Head(<<>>) = x)
====
SPECIFICATION Spec
PROPERTY P1
PROPERTY P2
PROPERTY P3
PROPERTY P4
PROPERTY P5
PROPERTY P6
