---- MODULE symmetry_incomparable ----
\* TLC picks a state's representative under SYMMETRY by comparing it with
\* its permutations: values of different kinds there are its error.
EXTENDS TLC
CONSTANTS a, b
VARIABLE bag
Keys == {a, b}
Swaps == Permutations(Keys)
Empty == bag = [k \in Keys |-> 0]
Fill == \E k \in Keys : bag' = [bag EXCEPT ![k] = "full"]
====
INIT Empty
NEXT Fill
SYMMETRY Swaps
CHECK_DEADLOCK FALSE
CONSTANTS a = a b = b
