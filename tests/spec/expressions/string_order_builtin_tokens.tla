---- MODULE string_order_builtin_tokens ----
\* The strings TLC interns before it reads a module order as it does: "["
\* before "+", so these sets differ before 3 meets TRUE. (#855)
VARIABLE lamp
Boot == lamp = "off"
Hold == UNCHANGED lamp
Differ == {<<"[", lamp>>, <<"+", 3>>} # {<<"[", "dim">>, <<"+", TRUE>>}
====
INIT Boot
NEXT Hold
INVARIANT Differ
CHECK_DEADLOCK FALSE
