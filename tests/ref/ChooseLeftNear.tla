---- MODULE ChooseLeftNear ----
\* Near misses of ChooseLeft and ChooseNest, each `not proved` as manyan-sem model says unknown: no side that has a value
\* decides the formula. TLC stops on the CHOOSE of each.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
FalseOr == (CHOOSE x : TRUE) = 1 \/ n = 2
TrueAnd == (CHOOSE x : TRUE) = 1 /\ n = 1
FalseImp == (CHOOSE x : TRUE) = 1 => n = 2
InOr == n = 2 \/ ((CHOOSE x : TRUE) = 1 /\ n = 1)
InAnd == (n = 2 \/ (CHOOSE x : TRUE) = 1) /\ n = 1
InImp == n = 1 => (n = 1 /\ (CHOOSE x : TRUE) = 1)
IfOpen == IF (CHOOSE x : TRUE) = 1 THEN TRUE ELSE n = 1
====
