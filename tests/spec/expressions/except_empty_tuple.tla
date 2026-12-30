---- MODULE except_empty_tuple ----
\* semantics: [f EXCEPT ![c] = e] is [y \in DOMAIN f |-> IF y = c THEN e
\* ELSE f[y]], so with DOMAIN f empty it is f, whatever c is (lean/'s ref
\* agrees). TLC fails on the tuple <<>> ("Attempted to access tuple at a
\* non integral index"), though not on [i \in {} |-> 1], the same value.
\* A non-empty tuple and a string key still fail: 1 = "a" is unknown.
\* options: -strict
EXTENDS Integers, TLC
ASSUME PrintT([<<>> EXCEPT !["a"] = 1])
ASSUME PrintT([<<>> EXCEPT !["a"].b = 1] = [i \in {} |-> 1])
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
