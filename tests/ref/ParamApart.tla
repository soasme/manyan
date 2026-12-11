---- MODULE ParamApart ----
\* A parameter named as a later definition (P(_) and P == ...): a bound
\* name means the same by any name, so ref names it apart (P#) and the
\* property is of the proved fragment.
EXTENDS Naturals
VARIABLE s
Ign(P(_)) == FALSE
L(p) == s
Init == s = 0
Next == s' = (s + 1) % 3
Spec == Init /\ [][Next]_s /\ WF_s(Next)
P == Ign(L) \/ []<>(s = 2)
====
