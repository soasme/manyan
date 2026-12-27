---- MODULE refusal_real ----
\* semantics: -strict adds, under TLC's refusal of a real number, a line that
\* says what it is and what to do with it (#165).
\* options: -strict
EXTENDS Naturals
VARIABLE x
Init == x = 1.5
Next == UNCHANGED x
====
INIT Init
NEXT Next
