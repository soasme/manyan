---- MODULE InstNestEn ----
\* open: sem_eq
\* As InstNest, with an `ENABLED` in the innermost module (#898): `flatOk?`
\* is false, so `sem_eq` is left open without asking the kernel.
VARIABLE x
V == INSTANCE InstNestEnN WITH y <- x
THEOREM Refines == V!NInit => TRUE
  OBVIOUS
====
