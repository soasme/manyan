---- MODULE fairness_subscript_error_disjunct ----
\* A disjunct WF_v(A) of a property is a condition TLC evaluates on each
\* state it finds, after the initial states, even where the other disjunct
\* decides the property: an error in v is the error.
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = 1
Next == s' = (s % 2) + 1
On == s' = (s % 2) + 1
Spec == Init /\ [][Next]_s
P == <>(s = 3) \/ WF_Head(<<>>)(On)
====
SPECIFICATION Spec
PROPERTY P
