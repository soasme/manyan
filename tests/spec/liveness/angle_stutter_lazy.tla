---- MODULE angle_stutter_lazy ----
\* <<A>>_v is FALSE on a step that leaves v unchanged, and TLC does not
\* evaluate A there (everystate-003).
\* options: -deadlock
VARIABLE b
Init == b \in {TRUE, FALSE}
Next == b' = FALSE
Spec == Init /\ [][Next]_b
P1 == <>~<>(<<CASE b -> FALSE>>_b)
P2 == <>~<>(<<CASE b -> FALSE>>_FALSE)
====
SPECIFICATION Spec
PROPERTY P1 P2
