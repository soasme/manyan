---- MODULE constant_eventually_error ----
\* (tlc-009) A constant eventuality that fails: TLC evaluates it as it builds
\* its tableau and reports an unexpected EvalException.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == <>(Head(<<>>) = 1)
====
SPECIFICATION Spec
PROPERTY Prop
