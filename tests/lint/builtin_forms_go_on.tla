---- MODULE builtin_forms_go_on ----
\* As SANY: [a, b] parses, to the error of [A] without its subscript; a
\* LET redefining a built-in is an error as it is met and, an operator,
\* again once its body is resolved, and the built-in stands. (make
\* fuzz-lint-oracle seeds 1213 and 1215, from infinite_sets and
\* counter_example_order_dump_trace_continue.)
VARIABLES x, y
P == [1, 2] /\ [x, y, Unknown]
Q == LET STRING == zz IN c
R == LET a \cup b == a IN TRUE
S == LET BOOLEAN[i \in {1}] == i IN BOOLEAN
====
