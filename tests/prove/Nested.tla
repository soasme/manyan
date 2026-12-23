---- MODULE Nested ----
\* open:
\* A `SUFFICES` or `WITNESS` proved by steps: their `QED` and that of the steps
\* after it are goals of their own names.
EXTENDS TLAPS

THEOREM Same == ASSUME NEW S, NEW x \in S PROVE x \in S
<1>1. SUFFICES x \in S
  <2>1. QED
    OBVIOUS
<1>2. QED
  OBVIOUS

THEOREM Wit == ASSUME NEW S, NEW x \in S PROVE \E y \in S : y = x
<1>1. WITNESS x \in S
  <2>1. QED
    OBVIOUS
<1>2. QED
  OBVIOUS
====
