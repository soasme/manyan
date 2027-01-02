---- MODULE ChooseSelfAssumeBad ----
\* `e # e` is FALSE of an unbounded CHOOSE too: the assumption fails.
ASSUME (CHOOSE x : TRUE) # (CHOOSE x : TRUE)
====
