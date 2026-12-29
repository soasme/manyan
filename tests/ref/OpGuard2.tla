---- MODULE OpGuard2 ----
\* A CASE inside an operator applied to a state-level and a temporal argument, a
\* guard of it a constant or an ENABLED.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Y == x
CF(a, F) == CASE FALSE -> []~F [] a >= 0 -> F
CE(a, F) == CASE ENABLED Next -> F [] a = 5 -> [](a >= 0)
CEBad(a, F) == CASE ENABLED Next -> []~F [] a = 5 -> [](a >= 0)
CEN(a, F) == CASE ~ENABLED Next -> [](a = 5) [] a \in 0..2 -> F
PConstFalse == CF(Y, []<>(x = 1))
PEnabled == CE(Y, []<>(x = 1))
PEnabledBad == CEBad(Y, []<>(x = 1))
PEnabledNot == CEN(Y, []<>(x = 1))
PEnabledNotBad == CEN(Y, <>[](x = 1))
====
