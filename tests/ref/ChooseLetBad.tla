---- MODULE ChooseLetBad ----
\* `c # c` is FALSE of a LET-named unbounded CHOOSE, and `e /\ FALSE` of one is FALSE.
VARIABLE n
Init == n = 0
Next == n' = n
Let == LET c == CHOOSE x : TRUE IN c # c
AndFalse == ((CHOOSE x : TRUE) = 1) /\ FALSE
====
