---- MODULE instance_constant_name_written ----
\* A name defined with arguments is not the constant of that name an INSTANCE
\* substitutes: SANY rejects it.
EXTENDS Integers
VARIABLE x
K(a, b) == a
I == INSTANCE Declared WITH K <- 0
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
