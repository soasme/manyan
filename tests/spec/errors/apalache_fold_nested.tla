---- MODULE apalache_fold_nested ----
\* (tlx-004) Folds nested three deep whose innermost operator fails: the
\* first application stops the check, at once. Apalache is its module, in
\* apalache_fold_nested.files.
EXTENDS Integers, Apalache
VARIABLE x
Inner(a, b) == <<>>[1]
Middle(a, b) == ApaFoldSet(Inner, a, {1, 2, 3})
Outer(a, b) == ApaFoldSet(Middle, a, {1, 2, 3, 4})
Init == x = ApaFoldSet(Outer, 0, {1, 2, 3, 4})
Next == UNCHANGED x
====
INIT Init
NEXT Next
