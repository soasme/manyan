---- MODULE variable_named_builtin ----
\* A variable or constant named TRUE, as SANY, is a built-in redefined,
\* and is no symbol: it crashed Manyan once its symbol went missing.
\* (make fuzz-lint-oracle seed 1218, from let_def2_not.)
VARIABLE TRUE, y
CONSTANT STRING
Init == y = TRUE /\ x = 1
====
