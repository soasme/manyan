---- MODULE function_name_again_order ----
\* As SANY, a function named as a definition before it, here TLC's, is an
\* error between its bounds' errors and its body's, and no other.
\* (make fuzz-lint-oracle seed 1215, from test45.)
EXTENDS TLC
PrintT[x \in Unknown] == zz
Q == yy
====
