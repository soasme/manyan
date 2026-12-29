---- MODULE filter_large_products ----
\* A filter of a record set or a product of more elements than a set may hold
\* is computed element by element, as TLC (#1319).
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(Cardinality({r \in [a : 1..2000, b : 1..1000] : r.a = 1}))
ASSUME PrintT(Cardinality({t \in (1..2000) \X (1..1000) : t[1] = 1}))
ASSUME PrintT({t \in (1..3) \X {"b", "a"} : t[1] > 1})
ASSUME PrintT({r \in [y : 1..2, x : {TRUE, FALSE}] : r.x})
====
