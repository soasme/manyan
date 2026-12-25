---- MODULE star_step_named_fact ----
\* The same, cited by the name of its level.
LEMMA TRUE
<*>one. TRUE
<*>two. TRUE
<*> QED
  BY <0>one, <0>two
VARIABLE zz
Begin == zz = 0
Move == zz' = zz
====
