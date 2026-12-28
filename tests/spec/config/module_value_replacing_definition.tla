---- MODULE module_value_replacing_definition ----
\* TLC ignores Low = [M]v where Low also replaces another name: Low and
\* that name both mean Low's definition. (#847)
EXTENDS Naturals
VARIABLE a
Low == 0..2
S == a = 0 /\ [][a < 4 /\ a' = a + 1]_a
P == a \in Nat
====
SPECIFICATION S
INVARIANT P
CONSTANT
 Low = [module_value_replacing_definition]{0}
 Nat <- [Naturals]Low
