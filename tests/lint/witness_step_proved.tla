---- MODULE witness_step_proved ----
\* A witness step has no proof, as SANY: a parse error.
EXTENDS Naturals
THEOREM \A k \in {1} : k = 1 => k < 2
<1> TAKE k \in {1}
<1> HAVE k = 1
<1> WITNESS 1 \in {1}
    OBVIOUS
<1> QED
====
