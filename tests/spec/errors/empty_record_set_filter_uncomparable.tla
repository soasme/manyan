\* A filter of a record set over an empty set made of elements that do not compare: an error, as TLC.
---- MODULE empty_record_set_filter_uncomparable ----
EXTENDS Naturals, TLC
ASSUME PrintT({r \in [f : {1, "a"}, g : {}] : TRUE})
====
