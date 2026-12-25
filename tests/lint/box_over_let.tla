---- MODULE box_over_let ----
\* [] and <> over a LET are not checked for the form [A]_v, as SANY: only an
\* operator application is.
EXTENDS Naturals
VARIABLE ctr
Shape == [](LET d == 3 e == d + 1 IN ctr' - ctr = e)
Dia == <>(LET d == 3 IN ctr' = d)
====
