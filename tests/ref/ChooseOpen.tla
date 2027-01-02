---- MODULE ChooseOpen ----
\* Unbounded CHOOSE that are not equal as written: TRUE is not decided, as `CHOOSE x : TRUE` is an
\* unspecified value that may be 1, and a renamed or extensionally equal predicate gives the same
\* CHOOSE in TLA+ (so `FALSE` must never be answered).
ASSUME (CHOOSE x : TRUE) = 1
ASSUME (CHOOSE x : TRUE) = (CHOOSE y : TRUE)
ASSUME (CHOOSE x : TRUE) = (CHOOSE x : x = x)
ASSUME (CHOOSE x : TRUE) # (CHOOSE y : TRUE)
====
