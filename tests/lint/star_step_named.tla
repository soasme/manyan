---- MODULE star_step_named ----
\* A step named <*>a or <+>a is an error, and has the name <n>a of its level, as SANY.
LEMMA TRUE
<+>one. TRUE
<*>two. TRUE
<*> QED
  BY <0>one, <1>one, <0>two, <1>two
====
