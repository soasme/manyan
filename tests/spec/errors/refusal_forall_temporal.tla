---- MODULE refusal_forall_temporal ----
\* semantics: -strict adds, under TLC's refusal of \AA, a line that
\* says what it is and what to do with it (#165).
\* options: -strict
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == \AA y : <>(y = x)
====
INIT Init
NEXT Next
PROPERTY P
