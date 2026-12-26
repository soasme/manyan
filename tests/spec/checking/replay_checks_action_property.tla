---- MODULE replay_checks_action_property ----
\* Doing the step again after an invariant fails to evaluate, TLC checks the
\* action properties of a successor it has: a violation ends it there. (#865)
EXTENDS Naturals, Sequences
VARIABLES trail, mark
Boot == trail = <<>> /\ mark = "a"
Grow == Len(trail) < 2 /\ trail' = Append(trail, 0) /\ mark' = mark
Flip == trail' = trail /\ mark' = (IF mark = "a" THEN "b" ELSE "a")
Move == Grow \/ Flip
Sound == Len(trail) # 1 \/ Head(<<>>) = 0
NoJump == [][trail' # <<0>>]_<<trail, mark>>
====
INIT Boot
NEXT Move
INVARIANT Sound
PROPERTY NoJump
CHECK_DEADLOCK FALSE
