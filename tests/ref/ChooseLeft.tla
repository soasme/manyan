---- MODULE ChooseLeft ----
\* An unbounded CHOOSE on the left of a connective the right side decides. In TLA+ each holds, and manyan-sem model
\* says so; TLC stops on the CHOOSE ("attempted to evaluate an unbounded CHOOSE"), as it does of `\in BOOLEAN` in
\* ChooseOutside's StateOr. TLC's answer is that error, so the proof does not claim these: `not proved`.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n' = n
LeftOr == (CHOOSE x : TRUE) = 1 \/ n = 1
LeftImp == (CHOOSE x : TRUE) = 1 => n = 1
====
