---- MODULE except_empty_function ----
\* A function over the empty set, kept in a state, takes an EXCEPT on a
\* string key as on any key outside its domain: a warning, and no change.
\* (Found by FuzzTLA's gbt corpus, where Manyan took it for the tuple
\* <<>> and failed.)
EXTENDS Integers
VARIABLE x
Init == x = [i \in {} |-> 1]
Next == x' = [x EXCEPT !["a"] = 2]
Inv == x = <<>>
====
INIT Init
NEXT Next
INVARIANT Inv
