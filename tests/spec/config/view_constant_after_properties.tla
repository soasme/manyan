---- MODULE view_constant_after_properties ----
\* TLC refuses a constant VIEW after it has taken the properties, the
\* constraints and the action constraints apart: here a property's FALSE
\* first (#204).
VARIABLE x
Init == x = 0
Next == x' = x
Prop == FALSE /\ []<>(x = 0)
View == TRUE
====
INIT Init
NEXT Next
VIEW View
PROPERTY Prop
