---- MODULE fairness_over_bracket_sets ----
\* A fairness subscript of another bracket form is one, as SANY.
VARIABLE ctr
A == WF_[x \in {1} |-> ctr](ctr' = ctr)
B == WF_[ctr EXCEPT !.a = 1](ctr' = ctr)
C == SF_[ctr -> ctr](ctr' = ctr)
====
