---- MODULE div_least_by_minus_one ----
\* The least 64-bit integer \div -1 is 2^63: refused, as an overflow of + or
\* * is, where it was no initial state.
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Least == (0 - 1073741824) * 1073741824 * 8
Init == x = Least \div (0 - 1)
Next == x' = x
====
INIT Init
NEXT Next
