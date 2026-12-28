\* An ALIAS that prints: TLC evaluates it on every state of a liveness
\* counterexample before it prints any of them.
---- MODULE alias_print_before_counterexample ----
EXTENDS Naturals, TLC
VARIABLE n
Step == n < 2 /\ n' = n + 1
Spec == n = 0 /\ [][Step]_n /\ WF_n(Step)
Shown == [n |-> n, seen |-> PrintT(<<"shown", n>>)]
Reaches == <>(n = 3)
====
SPECIFICATION Spec
PROPERTY Reaches
ALIAS Shown
CHECK_DEADLOCK FALSE
