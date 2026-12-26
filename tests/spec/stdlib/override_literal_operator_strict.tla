---- MODULE override_literal_operator_strict ----
\* options: -strict
\* semantics: an operator whose body is a numeral is an operator, and FoldLeft applies it
EXTENDS Naturals, Sequences, SequencesExt, TLC
VARIABLE v
Zed(a, b) == 5
ASSUME PrintT(FoldLeft(Zed, 0, <<4>>))
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
