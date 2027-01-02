---- MODULE ExceptSelfKeyRec ----
\* ExceptSelfKey with a recursive operator in the module, whose definitions are read one by one: a variable is
\* a name bound to a value there too.
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
RECURSIVE Fact(_)
Fact(k) == IF k = 0 THEN 1 ELSE k * Fact(k - 1)
Inv == [<<[i \in Nat |-> i]>> EXCEPT ![n] = @][1][n] = n /\ Fact(2) = 2
====
