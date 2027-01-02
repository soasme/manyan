---- MODULE monolith_over_apalache_modules ----
\* A module of the same file named Option or Variants is the spec's own, not
\* Apalache's built-in one.
EXTENDS Naturals, Option
VARIABLE x
Init == x = UNIT
Next == UNCHANGED x
Inv == x = 7 /\ Some(1) = 101
====
---- MODULE Option ----
EXTENDS Naturals
UNIT == 7
Some(x) == x + 100
====
INIT Init
NEXT Next
INVARIANT Inv
