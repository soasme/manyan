---- MODULE MutualFib ----
\* Recursive functions that apply each other (RECURSIVE), each application of one below it: fib1[n] is fib[n],
\* fib[n] is fib1[n - 1] + fib1[n - 2] where n >= 2.
EXTENDS Naturals
VARIABLE x
RECURSIVE fib
fib1[n \in Nat] == fib[n]
fib[n \in Nat] == IF n < 2 THEN n ELSE fib1[n - 1] + fib1[n - 2]
Init == x = 0
Next == x < 6 /\ x' = x + 1
Inv == fib1[x] = fib[x] /\ fib[6] = 8
====
