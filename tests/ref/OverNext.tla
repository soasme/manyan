---- MODULE OverNext ----
\* A definition of an extended module the configuration overrides for it
\* (Bound <- [OverNextLib] Small): x stops at 3, so Inv holds, and the
\* state x = 3 has no next one.
EXTENDS Naturals, OverNextLib
VARIABLE x
Small == 3
Init == x = 0
Next == x < Bound /\ x' = x + 1
Inv == x <= 3
====
