---- MODULE refusal_infinite_quantifier ----
\* options: -strict
\* semantics: -strict says what TLC refuses and where to take it (#165).
EXTENDS Integers
VARIABLE x
I == \A n \in Nat : n >= x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT I
