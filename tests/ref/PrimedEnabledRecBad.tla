---- MODULE PrimedEnabledRecBad ----
\* As PrimedEnabledRec, but the recursive function is read by the next-state action: the depth
\* its value is computed to is then a part of what ENABLED A means, so manyan-sem proof leaves it out.
EXTENDS Naturals
VARIABLE x
A == x < 2 /\ x' = x + 1
f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1] + 1
Init == x = 0
Next == x' = x + 1 /\ (ENABLED A)' /\ f[1] = 1
====
