---- MODULE except_select ----
\* A selector of an EXCEPT updates, !2 and on, is an error, as SANY; !1 is not.
EXTENDS Naturals, TLC
Store == <<1, 2, 3>>
Newer == [Store EXCEPT ![2] = 9, ![3] = 8]
Pa == Newer!1
Pb == Newer!2
Pc == Newer!3
Pd == Newer!4
Pe == Newer!<<
Pf == Newer!>>
Pk == Newer!(1)
Pl == Newer!@
One == [Store EXCEPT ![2] = 9]
Pg == One!2
Ph == One!1!1
Pi == One!1!2
Fld == [x |-> 1]
Two == [Fld EXCEPT !.x = 9]
Pj == Two!2
Pm == Two!2!1
Patched == [<<6, 7>> EXCEPT ![1] = 8]
ASSUME PrintT(Patched!2)
====
