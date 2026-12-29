---- MODULE cfg_double_question_replaced ----
\* `??` named in the configuration, as TLC reads it.
EXTENDS Naturals
VARIABLE x
a ?? b == a
Plus(a, b) == a + b
Init == x = 1 ?? 2
Next == x' = x
Inv == x = 3
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT ?? <- Plus
