---- MODULE theorem_then_unit_same_line ----
\* As SANY: a theorem's statement may be followed on its line by the next
\* unit, a definition or a declaration, as well as by its proof.
\* (make fuzz-lint-oracle seed 1214, from theorem_property_init_next.)
T == TRUE
THEOREM T B == 1
THEOREM TRUE VARIABLE x
THEOREM TRUE f[a \in {1}] == a
====
