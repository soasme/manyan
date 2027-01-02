---- MODULE ChooseNest ----
\* An unbounded CHOOSE inside a connective that another side decides, at any depth. TLC evaluates left to right and stops at
\* the side that decides, so it reaches the CHOOSE of none of these, and its answer is the model's: each holds, `AndOr`
\* and `Deep` aside, which are violated. The proof claims each.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
OrAnd == n = 1 \/ ((CHOOSE x : TRUE) = 1 /\ n = 2)
OrOr == (n = 1 \/ (CHOOSE x : TRUE) = 1) \/ n = 2
AndOr == (n = 1 \/ (CHOOSE x : TRUE) = 1) /\ n = 2
ImpOr == (n = 1 \/ (CHOOSE x : TRUE) = 1) => n = 1
Deep == n = 1 /\ (n = 2 \/ (n = 3 /\ (CHOOSE x : TRUE) = 1))
IfCond == IF n = 1 \/ (CHOOSE x : TRUE) = 1 THEN TRUE ELSE (CHOOSE x : TRUE) = 1
IfBranch == IF n = 1 THEN n = 1 \/ (CHOOSE x : TRUE) = 1 ELSE (CHOOSE x : TRUE) = 1
====
