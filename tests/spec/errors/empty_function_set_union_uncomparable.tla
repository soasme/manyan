\* A UNION over an empty set made of elements that do not compare: an error, as TLC.
---- MODULE empty_function_set_union_uncomparable ----
EXTENDS Naturals, TLC
ASSUME PrintT(UNION {[{1, "a"} -> {}]})
====
