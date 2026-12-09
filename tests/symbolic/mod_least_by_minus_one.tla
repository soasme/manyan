---- MODULE mod_least_by_minus_one ----
\* x % -1 is 0 for every x, the least 64-bit integer too: that x is not
\* pruned, as it was with a quotient past 64 bits. TLC's % takes no
\* negative divisor, so the state found replays by the other branch.
\* options: -length 0
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Least == (0 - 1073741824) * 1073741824 * 8
Init == x \in Int
Next == x' = x
Inv == IF x /= Least THEN x % (0 - 1) = 0 ELSE FALSE
====
INIT Init
NEXT Next
INVARIANT Inv
