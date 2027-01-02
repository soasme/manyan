---- MODULE ChooseLeft ----
\* An unbounded CHOOSE on the left of a connective the right side decides. In TLA+ each holds (`LeftAnd` is violated), and
\* manyan-sem model says so, so the proof claims it. TLC stops on the CHOOSE ("attempted to evaluate an unbounded CHOOSE"),
\* which is a limit of TLC, not the meaning of the formula.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
LeftOr == (CHOOSE x : TRUE) = 1 \/ n = 1
LeftImp == (CHOOSE x : TRUE) = 1 => n = 1
LeftImpIn == (CHOOSE x : TRUE) \in BOOLEAN => n = 1
LeftAnd == (CHOOSE x : TRUE) = 1 /\ n = 2
LeftNe == 1 # (CHOOSE x : TRUE) \/ n = 1
LeftNot == ~((CHOOSE x : TRUE) = 1) \/ n = 1
====
