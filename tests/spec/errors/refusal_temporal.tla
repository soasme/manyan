---- MODULE refusal_temporal ----
\* options: -strict
\* semantics: -strict says what TLC refuses and where to take it (#165).
EXTENDS Integers
VARIABLE x
P == \AA h : [](h = x)
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
PROPERTY P
