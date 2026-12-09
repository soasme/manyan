---- MODULE apalache_fold_guard ----
\* (tlx-003) A Boolean ApaFoldSet over two or more elements as a guard
\* before Next's primed assignments. Apalache is its module, in
\* apalache_fold_guard.files.
EXTENDS Integers, Apalache
VARIABLE x
L(a, b) == a
Init == x = 0
Next == \/ ApaFoldSet(L, TRUE, {1, 2}) /\ x' = x
        \/ x < 2 /\ ApaFoldSet(L, TRUE, {[f |-> TRUE], [f |-> FALSE]}) /\ x' = x + 1
====
INIT Init
NEXT Next
