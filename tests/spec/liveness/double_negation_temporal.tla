---- MODULE double_negation_temporal ----
\* (tlc-014) ~~F under a temporal operator is F, for a temporal F; each of
\* these holds.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
P1 == [](~(~([](x >= 0))))
P2 == ~(<>(~([](x >= 0))))
P3 == <>(~(~([](x >= 0))))
P4 == [](x >= 0 => ~(~([](x >= 0))))
P5 == <>(~(FALSE ~> FALSE)) => FALSE
P6 == ~(<>(~(x >= 0 ~> x >= 0)))
====
SPECIFICATION Spec
PROPERTY P1
PROPERTY P2
PROPERTY P3
PROPERTY P4
PROPERTY P5
PROPERTY P6
