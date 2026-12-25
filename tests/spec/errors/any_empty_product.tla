---- MODULE any_empty_product ----
\* semantics: A product or a record set with an empty factor is empty,
\* whatever its other factors are, so Any \X {} and [n1 : Any, n2 : {}] are
\* {}, and equal to {"ref"} \X {} and [ref : {}]. TLC asks whether Any is
\* empty first and refuses. As TLC: any_empty_product_tlc.
\* options: -strict
EXTENDS TLC
ASSUME PrintT(({"ref"} \X {}) = (Any \X {}))
ASSUME PrintT([ref : {}] = [n1 : Any, n2 : {}])
====
