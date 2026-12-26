\* A replacement qualified by a module cannot name a declared constant.
---- MODULE module_replacement_of_constant ----
EXTENDS TLC
CONSTANT Limit
Two == 2
ASSUME PrintT(Limit)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
CONSTANT Limit = 1
CONSTANT Limit <- [module_replacement_of_constant] Two
