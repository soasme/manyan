---- MODULE refusal_real ----
\* options: -strict
\* semantics: -strict says what TLC refuses and where to take it (#165).
EXTENDS Integers
VARIABLE x
I == x < 1.5
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT I
