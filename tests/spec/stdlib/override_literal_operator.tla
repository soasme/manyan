---- MODULE override_literal_operator ----
\* TLC keeps an operator whose body is a numeral or a string as that value,
\* which a CommunityModules override cannot apply (#824).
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
