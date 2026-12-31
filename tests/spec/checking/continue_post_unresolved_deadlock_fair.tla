\* options: -workers 1 -continue
---- MODULE continue_post_unresolved_deadlock_fair ----
\* As continue_post_unresolved_deadlock, with a fairness condition: the error
\* is reported once after the postcondition's, as the replay's, not twice, and
\* with no nested positions before it (#2026).
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
A0 == x' = Head(<<>>)
A1 == FALSE
Next == A0 \/ A1
Spec == Init /\ [][Next]_x /\ SF_x(A0)
Prop == []<><<A1>>_x
====
SPECIFICATION Spec
PROPERTY Prop
POSTCONDITION Post
CHECK_DEADLOCK TRUE
