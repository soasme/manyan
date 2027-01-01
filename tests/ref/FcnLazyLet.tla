---- MODULE FcnLazyLet ----
\* A function ref keeps unevaluated, [x \in S |-> e] over a set it does not enumerate, passed to an
\* operator a LET defines: read as a LET of each parameter, where each call of the operator is.
EXTENDS Integers
ASSUME LET Same(f) == f = f IN Same([i \in Nat |-> i])
ASSUME LET At3(f) == f[3] = 3 IN At3([i \in Nat |-> i])
ASSUME LET Differ(f, g) == f[3] # g[4] IN Differ([i \in Nat |-> i], [j \in Int |-> j + 1])
ASSUME LET Has(f, k) == k \in DOMAIN f IN Has([i \in Int |-> i], -1)
ASSUME LET At(f, k) == f[k] IN At([i \in Nat |-> i], 3) = 3 /\ At([i \in Int |-> i * i], -3) = 9
ASSUME LET Dom(f) == DOMAIN f IN 5 \in Dom([i \in Nat |-> i]) /\ -1 \notin Dom([i \in Nat |-> i])
ASSUME LET Id(f) == f IN Id([i \in Nat |-> i])[3] = 3
====
