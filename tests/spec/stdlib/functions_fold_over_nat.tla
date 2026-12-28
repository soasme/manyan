---- MODULE functions_fold_over_nat ----
\* FoldFunctionOnSet applies a function with no table, as one over Nat,
\* at each key (#826).
EXTENDS Naturals, Sequences, TLC, Functions
Add(e, acc) == Append(acc, e)
ASSUME PrintT(FoldFunctionOnSet(Add, <<>>, [i \in Nat |-> i + 1], {2, 1}))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
