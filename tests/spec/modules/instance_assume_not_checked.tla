---- MODULE instance_assume_not_checked ----
\* An ASSUME of a module instanced by name is not checked.
Cellar == INSTANCE Vault
VARIABLE lamp
Init == lamp = Cellar!Casks
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
