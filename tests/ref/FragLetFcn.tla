---- MODULE FragLetFcn ----
\* A LET f == [x \in Nat |-> x] inside a definition: f is a function ref keeps unevaluated, applied, under DOMAIN,
\* EXCEPTed and compared in the LET's body, as a definition of the module would be (FragFcnLazy).
EXTENDS Integers
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Applied == LET f == [x \in Nat |-> x] IN f[n] = n
Domain == LET f == [x \in Nat |-> x] IN n \in DOMAIN f /\ -1 \notin DOMAIN f
Excepted == LET f == [x \in Nat |-> x] IN [f EXCEPT ![n] = 7][n] = 7
Compared == LET f == [x \in Nat |-> x] IN f # [k \in 1 .. 3 |-> k]
ASSUME LET f == [x \in Nat |-> x] IN f[3] = 3
====
