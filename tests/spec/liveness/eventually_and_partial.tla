---- MODULE eventually_and_partial ----
\* (tlc-025) FALSE /\ e under <> is FALSE, whatever e: the property is
\* violated.
\* semantics: TLC evaluates e too as it builds its tableau, and fails.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == <>(FALSE /\ Head(<<>>) = 1)
====
SPECIFICATION Spec
PROPERTY Prop
