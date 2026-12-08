---- MODULE eventually_if_partial ----
\* (tlc-025) A branch of an IF under <> that no state reaches is not
\* evaluated: x = 3 is reached, and the property holds.
\* semantics: TLC evaluates the constant branch as it builds its tableau,
\* and fails.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>(IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)
====
SPECIFICATION Spec
PROPERTY Prop
