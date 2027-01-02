\* options: -length 2
\* semantics: Inv holds, for N is 2^63 in the configuration, above x: Apalache and -strict say so, with integers as wide as TLA+'s. -symbolic holds them in 64 bits, and refuses the model, naming the value.
---- MODULE wide_constant ----
EXTENDS Integers
CONSTANT
  \* @type: Int;
  N
VARIABLE
  \* @type: Int;
  x
Init == x = 0
Next == x' = x
Inv == x < N
====
CONSTANT N = 9223372036854775808
INIT Init
NEXT Next
INVARIANT Inv
