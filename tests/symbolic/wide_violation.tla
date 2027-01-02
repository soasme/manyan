\* options: -length 2
\* The step may leave 64 bits, where x = 2, but Inv is violated in the
\* initial state by x = 1, which is shown as Apalache shows it.
---- MODULE wide_violation ----
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Init == x \in 0..3
Next == x' = x * 4611686018427387904
Inv == x < 1
====
INIT Init
NEXT Next
INVARIANT Inv
