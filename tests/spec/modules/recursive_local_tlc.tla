---- MODULE recursive_local_tlc ----
\* A LOCAL definition of an operator declared RECURSIVE is the module's,
\* as SANY reads it: the RECURSIVE declaration is not LOCAL. CommunityModules'
\* Bitwise defines And so.
EXTENDS Naturals, M, TLC
ASSUME PrintT(Sum(3))
====
