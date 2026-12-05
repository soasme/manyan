---- MODULE proof_temporal_ok ----
VARIABLE v
THEOREM ASSUME NEW ACTION A PROVE A
<1> HAVE v
<1> QED
THEOREM ASSUME NEW STATE s, NEW S \in {s} PROVE []s
<1> HAVE TRUE
<1> PICK x \in {1} : <>(v = x)
<1> SUFFICES ASSUME NEW y \in {1} PROVE <>(v = y)
<1> QED
THEOREM []v
<1>1. TRUE
  <2> HAVE v
  <2> QED
<1> QED BY <1>1
====
