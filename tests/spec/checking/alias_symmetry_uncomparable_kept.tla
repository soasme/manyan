---- MODULE alias_symmetry_uncomparable_kept ----
\* options: -continue
\* Of an initial state whose ALIAS keeps the variable as it is, TLC does not
\* find the successor again, and with -continue reports that each time (#1038).
EXTENDS TLC
CONSTANTS a, b
VARIABLE bag
Swaps == Permutations({a, b})
Al == [bag |-> bag, one |-> 1]
Init == bag = [k \in {a, b} |-> 0]
Next == \E k \in {a, b} : bag' = [bag EXCEPT ![k] = "full"]
====
INIT Init
NEXT Next
SYMMETRY Swaps
ALIAS Al
CONSTANTS a = a b = b
