---- MODULE instance_enabled_kept_tlc ----
\* As TLC without -strict: an instance's variables in ENABLED are taken by
\* name, one the instance keeps too (#899).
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
