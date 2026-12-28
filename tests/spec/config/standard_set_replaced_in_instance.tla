---- MODULE standard_set_replaced_in_instance ----
\* Int replaced for the module that defines it reaches an instanced module too.
EXTENDS Integers
VARIABLE reading
M == INSTANCE Meter
Run == M!Behaviour
Narrow == -2..1
Low == reading <= 2
====
CONSTANT Int <- [Integers]Narrow
SPECIFICATION Run
INVARIANT Low
CHECK_DEADLOCK FALSE
