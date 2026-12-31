---- MODULE OnePointFormsBad ----
\* The one-point forms still find a violation: at x = 2, `\A v : v = x => v < 2` is FALSE.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E y : y = x + 1 /\ y < 3 /\ x' = y'
Point == \E v : v = x /\ v < 3
Every == \A v : v = x => v < 2
Only == (CHOOSE v : v = x) < 3
Some == \E v : v \in 0..2 /\ v = x
Each == \A v : v \in 0..2 => v < 3
Alive == \E v : v = x
Inv == Point /\ Every /\ Only /\ Some /\ Each /\ Alive
====
