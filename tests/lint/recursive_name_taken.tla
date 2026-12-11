---- MODULE recursive_name_taken ----
\* As SANY: a RECURSIVE declaration of a name already taken is not added,
\* so no definition defines it, an error once the module is resolved; and
\* a warning found twice, at one place, is given once.
\* (make fuzz-lint-oracle seed 1241, from def1_recursive_constant_rank1.)
x2 == 1
RECURSIVE x2(_)
x2(a) == x2(a)
y2(b) == 1
RECURSIVE y2(_)
y2(a) == 2
====
