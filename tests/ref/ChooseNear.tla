---- MODULE ChooseNear ----
\* Each of these reads an unbounded CHOOSE that is evaluated, or that no rewrite of ChooseOutside reaches: manyan-sem
\* answers unknown, never FALSE, and the proof does not claim it. `IF TRUE` takes the branch with the CHOOSE, `\A`
\* and `\E` over a set that is not empty read it, an operator reads its argument, `\/` is decided by a side that is
\* FALSE.
VARIABLE n
Read(a) == a = 1
Const(a) == 1
Both(a, b) == a = b
Init == n = 0
Next == n' = n
TakenIf == (IF TRUE THEN (CHOOSE x : TRUE) ELSE 2) = 2
NonEmptyAll == \A i \in {1} : (CHOOSE x : TRUE) = 1
NonEmptyEx == \E i \in {1} : (CHOOSE x : TRUE) = 1
Reads == Read(CHOOSE x : TRUE)
Second == Const(CHOOSE x : TRUE) = (CHOOSE x : TRUE)
ReadsOne == Both(CHOOSE x : TRUE, 1)
FalseOr == (CHOOSE x : TRUE) \in BOOLEAN \/ n = 1
====
