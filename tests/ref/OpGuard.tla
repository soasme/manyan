---- MODULE OpGuard ----
\* A CASE inside an operator applied to a state-level argument (a definition of the
\* variable), a guard of it a constant or an ENABLED: read with the others, where
\* the guards leave no value open.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Y == x
CF(a) == CASE FALSE -> [](a \in 0..1) [] a = 0 -> [](a \in 0..2) [] a >= 1 -> [](a \in 0..2)
CT(a) == CASE 1 = 1 -> [](a \in 0..2) [] a = 0 -> [](a \in 0..2)
CTBad(a) == CASE 1 = 1 -> [](a = 0) [] a = 0 -> [](a = 0)
CE(a) == CASE ENABLED Next -> [](a \in 0..2) [] a = 5 -> [](a \in 0..2)
CEBad(a) == CASE ENABLED Next -> [](a = 0) [] a = 5 -> [](a = 0)
CEN(a) == CASE ~ENABLED Next -> [](a = 5) [] a \in 0..2 -> [](a \in 0..2)
PConstFalse == CF(Y)
PConstTrue == CT(Y)
PConstTrueBad == CTBad(Y)
PEnabled == CE(Y)
PEnabledBad == CEBad(Y)
PEnabledNot == CEN(Y)
PConstFalseX == CF(x)
PEnabledX == CE(x)
====
