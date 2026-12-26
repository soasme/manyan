---- MODULE set_value_extra_brace ----
\* A set value with a trailing comma and a second closing brace: the first
\* brace is read as a third element, as TLC.
EXTENDS TLC
CONSTANT Fruit
ASSUME PrintT(Fruit)
VARIABLE bowl
Init == bowl = Fruit
Next == UNCHANGED bowl
====
CONSTANT Fruit = {fig, plum,}}
INIT Init
NEXT Next
