---- MODULE instance_enabled_kept ----
\* options: -strict
\* semantics: TLC takes a variable an instance keeps by name under ENABLED;
\* Specifying Systems 17.8 renames it as q <- q, so an argument's q' is apart
\* from the ENABLED's own (#899).
\* Unnamed (Try from the root's INSTANCE), named (I!Try) and two deep (H).
EXTENDS Naturals
VARIABLE q
INSTANCE instance_enabled_kept_mid
I == INSTANCE instance_enabled_kept_try
Init == q = 0
Next == q' = 1 - q
Inv == Try(q' = 2) /\ I!Try(q' = 2) /\ H
====
INIT Init
NEXT Next
INVARIANT Inv
