---- MODULE any_empty_product_tlc ----
\* As TLC, a product with Any in it is refused, though its other factor is
\* empty (upstream EmptySetEqAssume). As -strict: any_empty_product.
EXTENDS TLC
ASSUME PrintT(({"ref"} \X {}) = (Any \X {}))
====
