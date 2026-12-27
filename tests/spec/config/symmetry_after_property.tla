---- MODULE symmetry_after_property ----
\* TLC reads the whole configuration before it evaluates SYMMETRY: an error of
\* a later keyword is the one reported, and no warning precedes it (#1051).
EXTENDS TLC
CONSTANT a
VARIABLE x
Sym == Permutations({a})
Init == x = a
Next == UNCHANGED x
====
INIT Init
NEXT Next
CONSTANT a = a
SYMMETRY Sym
PROPERTY Sym
