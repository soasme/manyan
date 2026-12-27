---- MODULE next_fails_twice ----
\* TLC adds a state on which Next fails to its tableau, and on the error
\* adds it again: where that meets another node, Next fails again, and the
\* status is the first error's, 255, with no replay.
EXTENDS Integers
VARIABLES x, b
Init == x = 0 /\ b = FALSE
Next == x' = (CHOOSE k \in {1} : FALSE) /\ b' = b
Spec == Init /\ [][Next]_<<x, b>>
Prop == [](((b ~> FALSE) ~> b) ~> FALSE)
====
SPECIFICATION Spec
PROPERTY Prop
