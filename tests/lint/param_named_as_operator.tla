---- MODULE param_named_as_operator ----
\* As SANY: a parameter named as its operator is found where the operator's
\* name is checked, an error, and stands for its body, which goes on; a
\* label's parameters are matched to the bound identifiers themselves, so a
\* bound name left unbound is missing from it and the parameter is extra.
\* (make fuzz-lint-oracle seeds 1214 and 1215.)
VARIABLE x
Bounded(Bounded) == x = n
y(a) == 1
P == {lab(y) :: y : y \in {1}}
====
