---- MODULE ChooseOpen ----
\* Unbounded CHOOSE that are not the same as written: manyan-sem answers unknown, never FALSE. `CHOOSE x : TRUE`
\* may be 1, and TLA+ has a renamed or extensionally equal predicate give the same CHOOSE.
ASSUME (CHOOSE x : TRUE) = 1
ASSUME (CHOOSE x : TRUE) = (CHOOSE y : TRUE)
ASSUME (CHOOSE x : TRUE) = (CHOOSE x : x = x)
ASSUME (CHOOSE x : TRUE) # (CHOOSE y : TRUE)
====
