---- MODULE alias_symmetry_uncomparable ----
\* A successor SYMMETRY cannot compare, with an ALIAS: TLC finds it again and
\* prints it (#1038).
EXTENDS TLC
CONSTANTS a, b
VARIABLE bag
Swaps == Permutations({a, b})
Al == [copy |-> bag]
Init == bag = [k \in {a, b} |-> 0]
Next == \E k \in {a, b} : bag' = [bag EXCEPT ![k] = "full"]
====
INIT Init
NEXT Next
SYMMETRY Swaps
ALIAS Al
CONSTANTS a = a b = b
