\* options: -length 2
\* semantics: Inv is violated by x = 3, where y is -3 * 2^62, below -2^63. Apalache and -strict say so, with integers as wide as TLA+'s. -symbolic holds them in 64 bits, and refuses the model, naming the value.
---- MODULE wide_init_below ----
EXTENDS Integers
VARIABLES
  \* @type: Int;
  x,
  \* @type: Int;
  y
Init == x \in 0..3 /\ y = x * (0 - 4611686018427387904)
Next == x' = x /\ y' = y
Inv == y \div 2 > 0 - 3 * 2305843009213693952 \/ x < 3
====
INIT Init
NEXT Next
INVARIANT Inv
