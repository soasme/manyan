---- MODULE ChooseRightNear ----
\* Near misses of ChooseRight, each `not proved` as manyan-sem model says unknown: `Alone` reads the CHOOSE, `Undecided`
\* has a left side that is FALSE, `AndTrue` one that is TRUE of `/\`, `Taken` and `TakenElse` the branch with it, so each reads it (TLC stops on it, too).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
Alone == (CHOOSE x : TRUE) = 1
Undecided == n = 2 \/ (CHOOSE x : TRUE) = 1
AndTrue == n = 1 /\ (CHOOSE x : TRUE) = 1
Taken == IF n = 1 THEN (CHOOSE x : TRUE) = 1 ELSE TRUE
TakenElse == IF n = 2 THEN TRUE ELSE (CHOOSE x : TRUE) = 1
====
