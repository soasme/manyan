---- MODULE labeled_box_tableau ----
\* (tlc-008) A label on []P hides it from the split into an invariant: TLC
\* evaluates P in its tableau at the initial state, and an error there is
\* the error (exit 255), as for <>P.
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == lab :: [](Head(<<>>) = x)
====
SPECIFICATION Spec
PROPERTY Prop
