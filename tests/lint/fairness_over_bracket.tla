---- MODULE fairness_over_bracket ----
\* A fairness subscript of the form [v], with no _, is a parse error, as SANY.
VARIABLE ctr
Moves == <>WF_[ctr](ctr' = ctr) /\ TRUE
====
