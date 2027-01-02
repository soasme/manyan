---- MODULE ChooseSelfBad ----
\* `e # e` is FALSE of an unbounded CHOOSE too.
VARIABLE n
Init == n = 0
Next == n' = n
Never == (CHOOSE x : TRUE) # (CHOOSE x : TRUE)
====
