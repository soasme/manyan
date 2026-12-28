---- MODULE FragFcnLazy ----
\* A definition ref keeps unevaluated, Id == [i \in Nat |-> i], named where a function goes: applied
\* (Core.appFcn), under DOMAIN (SetE.domFcn), EXCEPTed (FcnE.except) and compared (Core.eqFcn).
\* Sub is outside: its body is a set, not a value of the fragment.
EXTENDS Naturals
VARIABLE n
Id == [i \in Nat |-> i]
Sub == [i \in Nat |-> SUBSET {i}]
Init == n = 1
Next == n < 3 /\ n' = n + 1
Applied == Id[n] = n
Domain == n \in DOMAIN Id /\ n + 5 \in DOMAIN Id
Excepted == [Id EXCEPT ![n] = 7][n] = 7 /\ [Id EXCEPT ![n] = 7][n + 1] = n + 1
Compared == Id # [k \in 1 .. 3 |-> k]
OutsideApp == Sub[n] = SUBSET {n}
OutsideDom == n \in DOMAIN Sub
OutsideExcept == [Sub EXCEPT ![n] = {}][n] = {}
OutsideCompared == Sub # [k \in 1 .. 3 |-> SUBSET {k}]
ASSUME Id[3] = 3
====
