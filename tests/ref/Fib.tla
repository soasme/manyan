---- MODULE Fib ----
\* A recursive function over Nat that applies itself at n - j, 1 <= j <= c, below IF n < c (strong recursion):
\* ref keeps it unevaluated, and the proof reads it as the function CHOOSE picks.
EXTENDS Integers
VARIABLE n
fib[k \in Nat] == IF k < 2 THEN k ELSE fib[k - 1] + fib[k - 2]
trib[k \in Nat] == IF k < 3 THEN 1 ELSE trib[k - 1] + trib[k - 2] + trib[k - 3]
Init == n = 0
Next == n < 9 /\ n' = n + 1
Inv == fib[n + 2] = fib[n] + fib[n + 1] /\ trib[n + 3] = trib[n] + trib[n + 1] + trib[n + 2]
ASSUME fib[10] = 55
ASSUME trib[5] = 9
====
