\* options: -length 2
\* semantics: Inv is violated by x = 3, where x * -2^62 is below -2^63. Apalache and -strict say so, with integers as wide as TLA+'s. -symbolic holds them in 64 bits, and refuses the model, naming the value.
---- MODULE wide_inv_below ----
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Init == x \in 0..3
Next == x' = x
Inv == x * (0 - 4611686018427387904) > 0 - 10 \/ x < 3
====
INIT Init
NEXT Next
INVARIANT Inv
