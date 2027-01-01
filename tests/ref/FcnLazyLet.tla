---- MODULE FcnLazyLet ----
\* A function ref keeps unevaluated, [x \in S |-> e] over a set it does not enumerate, passed to an
\* operator a LET defines whose body is the LET's own application: read as a LET of each parameter.
EXTENDS Integers
ASSUME LET Same(f) == f = f IN Same([i \in Nat |-> i])
ASSUME LET At3(f) == f[3] = 3 IN At3([i \in Nat |-> i])
ASSUME LET Differ(f, g) == f[3] # g[4] IN Differ([i \in Nat |-> i], [j \in Int |-> j + 1])
ASSUME LET Has(f, k) == k \in DOMAIN f IN Has([i \in Int |-> i], -1)
====
