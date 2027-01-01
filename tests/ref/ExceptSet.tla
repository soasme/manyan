---- MODULE ExceptSet ----
\* [f EXCEPT ![k] = e] of a function of sets ref keeps unevaluated, Sub == [i \in Nat |-> SUBSET {i}]:
\* e a set of names and literals (Excepted, Twice, InDomain, OutsideDomain), which does not read the old value.
\* AtOld names it with `@`, the old value a set kept unevaluated: outside the fragment.
EXTENDS Naturals
VARIABLE n
Sub == [i \in Nat |-> SUBSET {i}]
Init == n = 1
Next == n < 3 /\ n' = n + 1
Excepted == [Sub EXCEPT ![n] = {n, n + 1}][n] = {n + 1, n}
Twice == [Sub EXCEPT ![n] = {n}, ![n] = {n + 1}][n] = {n + 1}
InDomain == n \in DOMAIN [Sub EXCEPT ![n] = {n + 2}]
OutsideDomain == n + 4 \in DOMAIN [Sub EXCEPT ![n] = {n + 2}]
AtOld == [Sub EXCEPT ![n] = @][n] = SUBSET {n}
====
