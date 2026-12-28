---- MODULE have_step_proved ----
\* A have step has no proof, as SANY: a parse error.
EXTENDS Naturals
THEOREM \A k \in {1} : k = 1 => k < 2
<1> TAKE k \in {1}
<1> HAVE k = 1
<1> HAVE k = 1
    OBVIOUS
<1> QED
====
