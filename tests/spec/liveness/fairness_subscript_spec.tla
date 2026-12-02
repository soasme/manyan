---- MODULE fairness_subscript_spec ----
\* A specification's SF_v(A) is a condition TLC evaluates on each state as
\* it expands it, v first, though A is never enabled and the property
\* holds at the initial state: an error in v is the error.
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
