\* With an empty domain, the range of a function set is never asked for, so it need not be a set.
---- MODULE function_set_empty_domain ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE slot
Words(n) == UNION {[1..len -> 0] : len \in 0..n}
ASSUME PrintT([{} -> 7])
ASSUME PrintT(<<Cardinality([1..0 -> "a"]), [{} -> 7] = {<<>>}, <<>> \in [{} -> TRUE]>>)
ASSUME PrintT(Words(0))
Init == slot \in [{} -> 7]
Next == slot' \in [1..0 -> 7]
Empty == slot = <<>>
====
INIT Init
NEXT Next
INVARIANT Empty
