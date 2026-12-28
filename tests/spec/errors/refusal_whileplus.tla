---- MODULE refusal_whileplus ----
\* semantics: -strict adds, under TLC's refusal of a -+-> it does not check, a line that
\* says what it is and what to do with it (#165).
\* options: -strict
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == <>(x = 1) -+-> <>(x = 2)
====
INIT Init
NEXT Next
PROPERTY P
