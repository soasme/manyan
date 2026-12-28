\* A filter of an empty product or function set: TLC sorts the sets it is of
\* as it prints it, and fails on one whose elements do not compare.
---- MODULE empty_space_filter_uncomparable ----
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT({x \in {1, 2} \X {} : TRUE})
ASSUME PrintT([{1, 2} -> {}])
ASSUME PrintT({M \in [{2, 1} -> {}] : TRUE})
ASSUME PrintT(Cardinality({x \in {1, "a"} \X {} : TRUE}))
ASSUME PrintT({x \in {1, "a"} \X {} : TRUE} = {})
ASSUME PrintT({M : M \in [{1, "a"} -> {}]})
ASSUME PrintT({M \in [{1, "a"} -> {}] : TRUE})
====
