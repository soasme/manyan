\* A filter of a product over an empty set made of elements that do not compare: an error, as TLC.
---- MODULE empty_product_filter_uncomparable ----
EXTENDS Naturals, TLC
ASSUME PrintT({x \in {1, "a"} \X {} : TRUE})
====
