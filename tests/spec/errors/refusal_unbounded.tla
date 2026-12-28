---- MODULE refusal_unbounded ----
\* semantics: -strict adds, under TLC's refusal of an unbounded quantifier, a line that
\* says what it is and what to do with it (#165).
\* options: -strict
EXTENDS Naturals
VARIABLE x
Init == x = 0 /\ \E y : y = x
Next == UNCHANGED x
====
INIT Init
NEXT Next
