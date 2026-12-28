---- MODULE bags_local_names_hidden ----
\* Bags takes Naturals LOCALly: + is not exported to the module that extends it.
EXTENDS Bags
VARIABLE lamp
Init == lamp = 1 + 1
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
