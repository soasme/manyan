---- MODULE cfg_override_instance ----
\* The configuration's value of a name brought by an INSTANCE that makes its
\* own definitions, one LOCAL or of a module with parameters, is the root's
\* alone: the instanced module goes on using its own. (#822)
EXTENDS Naturals, TLC
INSTANCE OverParam WITH Base <- 5
LOCAL INSTANCE OverLocal
ASSUME PrintT(<<Lim, Twice, K, TwiceK>>)
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANT Lim = 7
CONSTANT K = 8
