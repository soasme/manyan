---- MODULE PrimedEnabledRecCall ----
\* As PrimedEnabledRecBad, but the recursive function's body calls an operator, whose arguments are then read
\* where the function is computed to a depth: manyan-sem proof leaves it out.
EXTENDS Naturals
VARIABLE x
A == x < 2 /\ x' = x + 1
S(k) == k + 1
f[n \in Nat] == IF n = 0 THEN 0 ELSE S(f[n - 1])
Init == x = 0
Next == x' = x + 1 /\ (ENABLED A)' /\ f[1] = 1
====
