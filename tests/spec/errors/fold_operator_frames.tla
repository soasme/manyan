---- MODULE fold_operator_frames ----
\* An error in the operator a Java method applies: TLC's nested expressions
\* keep the values made in it, as <<>> here (#221).
EXTENDS Integers, Sequences, SequencesExt
VARIABLES x
I == x = FoldLeft(LAMBDA a, b : <<>>[1], 1, <<1>>)
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
INVARIANT I
