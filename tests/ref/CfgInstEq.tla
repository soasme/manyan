---- MODULE CfgInstEq ----
\* As `CfgInst`, for `Old = 7`.
EXTENDS CfgInstB
VARIABLE x
J == INSTANCE CfgInstB
Init == x = 0
Next == UNCHANGED x
Inv == Reads = 7 /\ J!Reads = 7 /\ J!Old = 1
====
