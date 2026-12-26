---- MODULE cfg_override_shared_instance ----
\* A plain INSTANCE of a module without parameters shares its definitions, as
\* EXTENDS does: the configuration's value reaches their uses there too.
EXTENDS Naturals, TLC
INSTANCE SharedLib
ASSUME PrintT(<<K, TwiceK>>)
VARIABLE v
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANT K = 8
