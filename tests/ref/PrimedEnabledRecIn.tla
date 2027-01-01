---- MODULE PrimedEnabledRecIn ----
\* As PrimedEnabledRecBad, but the recursive function's body has an ENABLED, which is read at the depth
\* the function is computed to: manyan-sem proof leaves it out.
EXTENDS Naturals
VARIABLE x
A == x < 2 /\ x' = x + 1
f[n \in Nat] == IF n = 0 THEN 0 ELSE IF ENABLED A THEN f[n - 1] + 1 ELSE f[n - 1]
Init == x = 0
Next == x' = x + 1 /\ (ENABLED A)' /\ f[1] >= 0
====
