---- MODULE coverage_unevaluated_prime_argument ----
\* x' = 1 passed to an operator that never evaluates it is no assignment to
\* TLC, which so prints no line of its own for it, though it counts 0 (#1300).
\* options: -coverage 1
EXTENDS Naturals
VARIABLE x
None(P) == {P : i \in {}}
Init == x = 0
Next == /\ None(x' = 1) = {}
        /\ x' = x
====
INIT Init
NEXT Next
