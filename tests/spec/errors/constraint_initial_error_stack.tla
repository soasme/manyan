---- MODULE constraint_initial_error_stack ----
\* An error in a CONSTRAINT on an initial state: TLC prints its nested
\* expressions, Init's conjunct first (#213).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 0
C == 1 \div 0 = x
====
INIT Init
NEXT Next
CONSTRAINT C
