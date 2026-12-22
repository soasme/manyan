---- MODULE ClashDecl ----
\* SANY rejects it.
EXTENDS ClashDeclared, ClashOne
VARIABLE x
Init == x = R
Next == UNCHANGED x
====
