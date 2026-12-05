---- MODULE proof_temporal_take ----
VARIABLE v
THEOREM ASSUME NEW TEMPORAL F PROVE F
<1> TAKE x \in {1}
<1> WITNESS 1 \in {1}
<1> CASE TRUE
  <2> HAVE TRUE
  <2> QED
<1> QED
  <2> CASE TRUE
    <3> TAKE y \in {v}
    <3> QED
  <2> QED
====
