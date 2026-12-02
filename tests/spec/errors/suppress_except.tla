---- MODULE suppress_except ----
\* -suppressMessages 2255: the warning of a state-level PROPERTY is not
\* printed, but TLC keeps it among those printed, so the EXCEPT's warning
\* after it has no line on -nowarning.
\* options: -suppressMessages 2255
VARIABLE x
Init == x = [a |-> 1]
Next == x' = [x EXCEPT !.b = 2]
Spec == Init /\ [][Next]_x
P == "a" \in DOMAIN x
====
SPECIFICATION Spec
PROPERTY P
