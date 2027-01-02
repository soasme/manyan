\* options: -length 2
\* semantics: Inv is violated after the step, where x is -3 * 2^62, below -2^63. Apalache and -strict say so, with integers as wide as TLA+'s. -symbolic holds them in 64 bits, and refuses the model, naming the value.
---- MODULE wide_action_below ----
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Init == x = 0 - 4611686018427387904
Next == x' = x + x + x
Inv == x \div 3 > 0 - 4611686018427387904
====
INIT Init
NEXT Next
INVARIANT Inv
