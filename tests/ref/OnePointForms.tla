---- MODULE OnePointForms ----
\* TLC refuses a quantifier over all values. Each of these forms is read as the bounded
\* form or the value it is (Specifying Systems, section 16.1): `\E x : x = e /\ P` and
\* `\A x : x = e => P` over `{e}`, `CHOOSE x : x = e` as `e`, `\E x : x \in S /\ P`
\* and `\A x : x \in S => P` over `S`. The bound name reads as a constant: `y'` of
\* `y = x + 1 /\ x' = y'` is `y`, not `(x + 1)'`.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E y : y = x + 1 /\ y < 3 /\ x' = y'
Point == \E v : v = x /\ v < 3
Every == \A v : v = x => v < 3
Only == (CHOOSE v : v = x) < 3
Some == \E v : v \in 0..2 /\ v = x
Each == \A v : v \in 0..2 => v < 3
Alive == \E v : v = x
Inv == Point /\ Every /\ Only /\ Some /\ Each /\ Alive
====
