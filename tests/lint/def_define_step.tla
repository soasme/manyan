---- MODULE def_define_step ----
\* A DEFINE step's name may be in a DEF clause, as SANY; another step's may not.
EXTENDS Naturals
THEOREM Easy == 1 + 1 = 2
<1>a. DEFINE Unit == 1
<1>b. Unit = 1
  BY DEF <1>a
<1>c. 2 = 2
  OBVIOUS
<1>d. Unit = 1
  BY DEF <1>c
<1>q. QED
  BY <1>b
====
