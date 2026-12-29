---- MODULE TwoPath ----
\* open: D_nodup sem_eq
\* A module extended along two paths, one of them not plain (a `LOCAL
\* INSTANCE`): `Twice` is listed twice, so `D_nodup` is open, and has one
\* `lookup_Twice` (#985).
EXTENDS TwoPathQ, TwoPathS
THEOREM Four == Twice(2) = 4
  BY DEF Twice
====
