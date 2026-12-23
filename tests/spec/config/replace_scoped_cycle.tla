\* D <- [N] E where E calls I!D: constants that call each other overflow
\* TLC's stack, here in an ASSUME, where Manyan's own stack overflowed
\* (exit 139).
---- MODULE replace_scoped_cycle ----
EXTENDS Integers
VARIABLE x
I == INSTANCE N WITH K <- 1
E == 1 + I!D
ASSUME E > 0
Init == x = 0
Next == x' = x
====
CONSTANT D <- [N] E
INIT Init
NEXT Next
