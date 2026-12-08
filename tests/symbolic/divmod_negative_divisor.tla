---- MODULE divmod_negative_divisor ----
\* (apalache-bmc-008) x \div y and x % y for a y < 0, which TLA+ leaves
\* unspecified, are each one value, the same each time they are evaluated.
\* options: -length 1
EXTENDS Integers
VARIABLES
    \* @type: Int;
    x,
    \* @type: Int;
    y
Init == x \in -3..3 /\ y \in {-2, 2}
Next == UNCHANGED <<x, y>>
Q == x \div y
Same == Q = Q /\ x % y = x % y
====
INIT Init
NEXT Next
INVARIANT Same
