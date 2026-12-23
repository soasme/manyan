---- MODULE wf_unprimed_subscript ----
\* WF_v(A) where A leaves x, a variable of v, without a next value: TLC's own
\* error, at v (#205).
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
A == y' = x
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(A)
Prop == []<>(x = 0)
====
SPECIFICATION Spec
PROPERTY Prop
