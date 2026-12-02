---- MODULE suppress_state_property ----
\* -suppressMessages 2255: the warning of a state-level PROPERTY is not
\* printed.
\* options: -suppressMessages 2255
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
P == x = 0
====
SPECIFICATION Spec
PROPERTY P
