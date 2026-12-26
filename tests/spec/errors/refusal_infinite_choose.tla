---- MODULE refusal_infinite_choose ----
\* options: -strict
\* semantics: -strict says what TLC refuses and where to take it (#165).
EXTENDS Integers
VARIABLE x
I == (CHOOSE n \in Nat : n > x) = 1
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT I
