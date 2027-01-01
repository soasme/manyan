---- MODULE FcnLazyLetBad ----
\* FcnLazyLet's functions, one wrong claim each, in one assumption: it is FALSE only if each is.
EXTENDS Integers
ASSUME (LET Same(f) == f # f IN Same([i \in Nat |-> i])) \/ (LET At3(f) == f[3] = 4 IN At3([i \in Nat |-> i]))
  \/ (LET Differ(f, g) == f[3] = g[4] IN Differ([i \in Nat |-> i], [j \in Int |-> j + 1]))
  \/ (LET Has(f, k) == k \notin DOMAIN f IN Has([i \in Int |-> i], -1))
====
