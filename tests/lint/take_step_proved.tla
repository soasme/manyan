---- MODULE take_step_proved ----
\* A take step has no proof, as SANY: a parse error.
EXTENDS Naturals
THEOREM \A k \in {1} : k = 1 => k < 2
<1> TAKE k \in {1}
<1> HAVE k = 1
<1> TAKE j \in {1}
    OBVIOUS
<1> QED
====
