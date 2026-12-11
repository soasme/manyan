---- MODULE instance_after_operator ----
\* As SANY, only a name's definition may be an instance: I == INSTANCE M
\* or I(p) == INSTANCE M; an operator's, -. a == INSTANCE M, is a parse
\* error at INSTANCE. (make fuzz-lint-oracle seed 1244.)
UNION B == INSTANCE Naturals
====
