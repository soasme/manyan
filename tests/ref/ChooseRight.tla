---- MODULE ChooseRight ----
\* An unbounded CHOOSE on the right of a connective whose left side decides it: TLC does not evaluate it either
\* (`\/` stops at a TRUE side, `/\` at a FALSE, `=>` at a FALSE, `IF` takes one branch), so each invariant holds (or, of `And`, is violated)
\* in TLC as in manyan-sem model, and the proof claims it.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
OrEq == n = 1 \/ (CHOOSE x : TRUE) = 1
OrNe == n = 1 \/ (CHOOSE x : TRUE) # 1
OrIn == n = 1 \/ (CHOOSE x : TRUE) \in BOOLEAN
Imp == n > 5 => (CHOOSE x : TRUE) = 1
And == n = 2 /\ (CHOOSE x : TRUE) = 1
OrNot == n = 1 \/ ~((CHOOSE x : TRUE) = 1)
OrSwap == n = 1 \/ 1 = (CHOOSE x : TRUE)
Else == IF n = 1 THEN TRUE ELSE (CHOOSE x : TRUE) = 1
Then == IF n = 2 THEN (CHOOSE x : TRUE) = 1 ELSE TRUE
====
