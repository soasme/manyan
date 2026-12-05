---- MODULE terse_assert ----
\* -terse: an invariant failing in Assert prints its argument as it is kept.
\* options: -terse
EXTENDS Naturals, TLC
VARIABLE a
f[n \in Nat] == IF n = 0 THEN 1 ELSE n * f[n - 1]
Init == a = 0
Next == a' = a + 1
Inv == a < 1 \/ Assert(FALSE, <<f, [x \in {1} \X {2} |-> 1], SUBSET {1}, {x \in SUBSET {1} : TRUE}>>)
====
INIT Init
NEXT Next
INVARIANT Inv
