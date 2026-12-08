---- MODULE apalache_fold_subset ----
\* (apalache-bmc-020, apalache-bmc-021) A set of sets or of functions that
\* a fold or an IF yields is the set itself: the action that ranges over it
\* fires, to the violation. Apalache is its module, in
\* apalache_fold_subset.files.
EXTENDS Integers, Apalache
VARIABLE step
L(a, b) == SUBSET {"1", "2"}
F(a, b) == [{1, 2, 3} -> BOOLEAN]
Init == step = 0
Next == \/ \E p \in ApaFoldSet(L, {}, {"1", "2", "3"}) : step < 5 /\ step' = step + 1
        \/ \E p \in ApaFoldSeqLeft(F, {}, <<"1", "2">>) : step < 5 /\ step' = step + 1
        \/ \E p \in IF step >= 0 THEN SUBSET {"1"} ELSE {{"9"}} : step < 5 /\ step' = step + 1
Inv == /\ ApaFoldSet(L, {}, {"1", "2", "3"}) # {}
       /\ (IF step >= 0 THEN [{1, 2, 3} -> BOOLEAN] ELSE {}) # {}
       /\ step <= 1
====
INIT Init
NEXT Next
INVARIANT Inv
