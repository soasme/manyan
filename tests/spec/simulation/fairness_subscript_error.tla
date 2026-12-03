---- MODULE fairness_subscript_error ----
\* A simulation evaluates the conditions of the properties and fairness on
\* each state and step of a behavior, as TLC adds them to its graph: an
\* error in a subscript is the error, though the property holds without it.
\* options: -simulate num=1 -depth 5 -seed 540
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = 1
Next == s' = (s % 2) + 1
Never == s' = 3 /\ FALSE
Spec == Init /\ [][Next]_s /\ SF_Head(<<>>)(Never)
P == <>(s = 1)
====
SPECIFICATION Spec
PROPERTY P
