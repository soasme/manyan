---- MODULE refusal_not_enumerable ----
\* semantics: -strict adds, under TLC's refusal of a quantifier over Nat, a line that
\* says what it is and what to do with it (#165).
\* options: -strict
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inv == \A n \in Nat : n >= x
Next == UNCHANGED x
====
INIT Init
NEXT Next
INVARIANT Inv
