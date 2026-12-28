---- MODULE refusal_hidden ----
\* semantics: -strict adds, under TLC's refusal of an \EE it does not check, a line that
\* says what it is and what to do with it (#165).
\* options: -strict
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == \EE y : [](y = x) /\ <>(y = 1)
====
INIT Init
NEXT Next
PROPERTY P
