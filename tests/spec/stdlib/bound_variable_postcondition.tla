---- MODULE bound_variable_postcondition ----
\* Lib's Max binds x, the name of a variable here: TLC does not compute P
\* once, so it is no constant but a postcondition evaluated, and false (#211).
EXTENDS Lib
VARIABLE x
Init == x = 0
Next == x' = 0
P == Max({1}) = 0
====
INIT Init
NEXT Next
POSTCONDITION P
