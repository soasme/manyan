---- MODULE next_fails_once ----
\* As next_fails_twice, but the second time meets no node anew: TLC replays
\* the step, whose error gives the status, 75.
EXTENDS Integers
VARIABLES x, b
Init == x = 0 /\ b = FALSE
Next == x' = (CHOOSE k \in {1} : FALSE) /\ b' = b
Spec == Init /\ [][Next]_<<x, b>>
Prop == ~b ~> b
====
SPECIFICATION Spec
PROPERTY Prop
