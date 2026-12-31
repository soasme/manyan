---- MODULE PrimedEnabledRec ----
\* (ENABLED A)' in a module that defines a recursive function: the model deadlocks at x = 1 as in
\* PrimedEnabled; manyan-sem proof covers it, as the recursive function is read by no claim.
EXTENDS Naturals
VARIABLE x
A == x < 2 /\ x' = x + 1
f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1] + 1
Init == x = 0
Next == x' = x + 1 /\ (ENABLED A)'
====
