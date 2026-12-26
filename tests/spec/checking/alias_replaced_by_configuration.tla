---- MODULE alias_replaced_by_configuration ----
\* The ALIAS is what the configuration substitutes for the name. (#862)
EXTENDS Naturals
VARIABLE a
I == a = 0
N == a' = a + 1
P == a < 1
Shown == [first |-> a]
Other == [second |-> a]
ConstR == [first |-> 1]
ConstO == [second |-> 1]
====
INIT I
NEXT N
INVARIANT P
CONSTANT Shown <- Other
ALIAS Shown
