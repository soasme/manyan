---- MODULE CfgInst ----
\* A replacement, `Old <- New`, reaches the definitions an instance copies
\* that use `Old`; the instance's `J!Old` is its own, and stays. It does not
\* reach an instance's definition of the same name as one of this module's.
EXTENDS CfgInstB
VARIABLE x
J == INSTANCE CfgInstB
P(d) == INSTANCE CfgInstB
K == INSTANCE CfgInstC
I == INSTANCE CfgInstO
Own == 2
New == 5
Nf(n) == n + 100
Init == x = 0
Next == UNCHANGED x
Inv == /\ Reads = 5 /\ G = 100 /\ Own = 5
       /\ J!Reads = 5 /\ J!Old = 1 /\ J!G = 100
       /\ P(0)!Reads = 5 /\ P(0)!Old = 1 /\ P(0)!G = 100
       /\ K!L!Reads = 5 /\ K!L!Old = 1 /\ K!M = 5
       /\ I!OwnReads = 1
====
