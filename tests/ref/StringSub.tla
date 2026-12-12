---- MODULE StringSub ----
\* A subscript that is a set no step changes: <<A>>_STRING is never
\* taken, so WF_STRING(Next) asks nothing and P fails; [Next]_Nat holds.
EXTENDS Naturals
VARIABLE s
Init == s = 0
Next == s' = (s + 1) % 2
Spec == Init /\ [][Next]_s /\ WF_STRING(Next)
P == []<>(s = 1)
Q == [][Next]_Nat
====
