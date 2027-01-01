---- MODULE QuantNear ----
\* Unbounded quantifiers read as bounded ones only where the body opens with
\* `x \in S` or `x = e`, `x` not in `e`: the rest stay unknown, and do not
\* decide a disjunction that another disjunct decides.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Free == \E y : y = y + 1 /\ x >= 0
Outside == \E y : y \notin Nat
Late == \E y : y \in 0..2 /\ y >= 0 /\ y = x
Inv == Free \/ Outside \/ Late
====
