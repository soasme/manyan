---- MODULE fairness_subscript_error ----
\* SF_v(A) of a property TLC evaluates on each step, v first, even when A
\* is never enabled: an error in v is the error.
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = 1
Next == s' = (s % 2) + 1
Never == s' = 3 /\ FALSE
Spec == Init /\ [][Next]_s
P == SF_Head(<<>>)(Never)
====
SPECIFICATION Spec
PROPERTY P
