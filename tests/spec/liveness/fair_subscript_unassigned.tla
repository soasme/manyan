---- MODULE fair_subscript_unassigned ----
\* options: -strict
\* semantics: ENABLED <<A>>_<<x, y>> leaves y' free (Specifying Systems 16.1.4), so A is enabled while x < 2, and the run deadlocks at x = 2; TLC fails on y' (fair_subscript_unassigned_tlc)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x < 2 /\ x' = x + 1
Next == A /\ y' = y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(A)
P == <>(x = 2)
====
SPECIFICATION Spec
PROPERTY P
