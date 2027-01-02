\* options: -length 2
\* semantics: Inv is violated after the step, where x is 2^63. Apalache and -strict say so, with integers as wide as TLA+'s. -symbolic holds them in 64 bits, and refuses the model, naming the value.
---- MODULE wide_action_above ----
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Init == x = 4611686018427387904
Next == x' = x + x
Inv == x \div 2 < 4611686018427387904
====
INIT Init
NEXT Next
INVARIANT Inv
