---- MODULE eventually_always_sqact_subscript ----
\* [A]_v of <>[][A]_v is A \/ v' = v: on a step where A holds, as on each
\* step here, TLC does not evaluate v.
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = 1
Next == s' = (s % 2) + 1
Spec == Init /\ [][Next]_s
P == <>[][s' \in {1, 2}]_(Head(<<>>))
====
SPECIFICATION Spec
PROPERTY P
