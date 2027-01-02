---- MODULE symmetry_compared_again ----
\* A state SYMMETRY compares without an error, though its function has
\* values of two kinds, is made again by another action and is not compared
\* again; a state it cannot compare still ends the check, as TLC does.
EXTENDS TLC
CONSTANTS a, b, c
VARIABLES f, n
Swaps == Permutations({a, b})
Init == f = [k \in {a, b, c} |-> 0] /\ n = 0
Once == n = 0 /\ n' = 1 /\ f' = [f EXCEPT ![a] = 1, ![c] = "s"]
Again == n = 0 /\ n' = 1 /\ f' = [f EXCEPT ![c] = "s", ![a] = 1]
Bad == n = 1 /\ n' = 2 /\ f' = [k \in {a, b, c} |-> IF k = a THEN "s" ELSE 0]
Next == Once \/ Again \/ Bad
====
INIT Init
NEXT Next
SYMMETRY Swaps
CONSTANTS a = a b = b c = c
