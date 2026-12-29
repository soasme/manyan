---- MODULE CaseOp ----
\* A CASE inside an operator applied to a state-level argument: the guards
\* are read where the call writes them.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Total(a) == CASE a = 0 -> [](x \in 0..2) [] a >= 1 -> [](x \in 0..2)
Bad(a) == CASE a = 0 -> [](x = 0) [] a >= 1 -> [](x = 0)
Oth(a) == CASE a = 0 -> []TRUE [] OTHER -> [](x \in 0..2)
Gap(a) == CASE a = 0 -> []TRUE [] a = 1 -> []TRUE
Differ(a) == CASE a >= 0 -> []TRUE [] a < 5 -> <>FALSE
PTotal == Total(x)
PBad == Bad(x)
POth == Oth(x)
PGap == Gap(x)
PDiffer == Differ(x)
====
