---- MODULE fair_subscript_unassigned_tlc ----
\* As TLC, WF_<<x, y>>(A) whose A leaves y' unassigned fails to evaluate the
\* subscript: TLC makes the tuple <<x, y>>' whole, where Manyan stopped at x,
\* the first element to change (#253). -strict: fair_subscript_unassigned.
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
