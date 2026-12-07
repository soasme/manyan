---- MODULE module_value_instance ----
\* A definition of a module given a value for it alone, seen through
\* instances with a name and without: each the value, as TLC.
EXTENDS TLC
INSTANCE Lib WITH c <- 1
I == INSTANCE Lib WITH c <- 3
ASSUME PrintT(<<A0, A1, I!A0, I!A1>>)
====
CONSTANT A0 = [Lib] 9
