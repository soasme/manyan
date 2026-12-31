\* options: -workers 1 -continue
---- MODULE continue_post_unresolved_deadlock ----
\* With -continue, an error in Next on a state with no successor and a
\* postcondition TLC cannot resolve: after the postcondition's exception TLC
\* goes on to replay the step, and reports the error again, with its nested
\* positions, and exits 255 (#2026).
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
A == x' = Head(<<>>)
Next == A
Spec == Init /\ [][Next]_x
Prop == []<><<A>>_x
====
SPECIFICATION Spec
PROPERTY Prop
POSTCONDITION Post
CHECK_DEADLOCK TRUE
