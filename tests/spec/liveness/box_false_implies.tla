---- MODULE box_false_implies ----
\* ([]FALSE) => Q holds, yet TLC evaluates Q as it builds the tableau, at
\* the initial state: an error there is the error.
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = 1
Next == s' = (s % 2) + 1
Spec == Init /\ [][Next]_s
P == ([](FALSE)) => (Head(<<>>) = s)
====
SPECIFICATION Spec
PROPERTY P
