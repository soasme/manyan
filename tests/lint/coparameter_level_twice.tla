---- MODULE coparameter_level_twice ----
\* SANY reports an argument's level error twice where it is also a
\* co-parameter's: the same text under another error code, which its
\* Errors does not take for a repeat. (make fuzz-lint-oracle seeds 1213,
\* 1216 and 1217.)
VARIABLE x
F(a) == a'
Ap(Op(_), v) == (Op(v))'
P == Ap(F, x')
====
