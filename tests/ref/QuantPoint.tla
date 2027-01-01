---- MODULE QuantPoint ----
\* \E, \A and CHOOSE over all values, whose body opens with `y \in S` or
\* `y = e`: the quantifier over a set (the one-point rules). TLC refuses
\* them: its \E and \A are bounded.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
InSet == \E y : y \in 0..2 /\ y = x
AllIn == \A y : y \in 0..2 => y <= 2
Point == \E y : y = x + 1 /\ y > 0
Every == \A y : y = x => y < 3
Exists == \E y : y = x
Pick == (CHOOSE y : y = x) = x
Sole == (CHOOSE y : y \in {x} /\ y >= 0) = x
====
