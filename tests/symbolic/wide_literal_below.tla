\* options: -length 2
\* semantics: Inv holds, for -9223372036854775809 is below x: Apalache and -strict say so, with integers as wide as TLA+'s. -symbolic holds them in 64 bits, and refuses the model, naming the value.
---- MODULE wide_literal_below ----
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Init == x = 0
Next == x' = x
Inv == x > 0 - 9223372036854775809
====
INIT Init
NEXT Next
INVARIANT Inv
