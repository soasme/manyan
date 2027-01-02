---- MODULE ChooseOutside ----
\* Each of these is TRUE of an unbounded CHOOSE that is never evaluated, and manyan-sem model says so; the proof
\* reads no such part yet (an operator's unused argument, a branch not taken, an empty quantifier, `\/` decided by
\* a side of the state), so each is not proved.
VARIABLE n
Const(a) == 1
Same(a) == a = a
Init == n = 0
Next == n' = n
Unused == Const(CHOOSE x : TRUE) = 1
Param == Same(CHOOSE x : TRUE)
DeadIf == IF FALSE THEN (CHOOSE x : TRUE) ELSE 2 = 2
EmptyAll == \A i \in {} : (CHOOSE x : TRUE) = 1
StateOr == (CHOOSE x : TRUE) \in BOOLEAN \/ n = 0
====
