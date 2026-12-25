---- MODULE CfgInstMod ----
\* `Old <- [CfgInstB] New` replaces the body of `CfgInstB`'s `Old`, which
\* every instance's `J!Old` shares.
EXTENDS CfgInstB
VARIABLE x
J == INSTANCE CfgInstB
New == 5
Init == x = 0
Next == UNCHANGED x
Inv == Reads = 5 /\ J!Reads = 5 /\ J!Old = 5
====
