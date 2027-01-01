---- MODULE FragSetCase ----
\* A CASE whose arms are sets ref keeps apart from its guards: the true arms are one set (the only true arm, or each true
\* arm the same set), and the CASE is that set (SetE.case). OTHER answers where no guard is true.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Case1 == (CASE n < 5 -> SUBSET {n} [] OTHER -> {}) = SUBSET {n}
Case2 == (CASE n > 5 -> SUBSET {n} [] OTHER -> {}) = {}
Case3 == {n} \in (CASE n < 5 -> SUBSET {n} [] OTHER -> {})
ASSUME (CASE 1 = 1 -> SUBSET {1} [] OTHER -> {}) = {{}, {1}}
====
