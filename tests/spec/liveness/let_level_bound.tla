---- MODULE let_level_bound ----
\* TLC bounds a LET's level by its definitions' too (getLevelBound): []P
\* with P a LET defining an action is no invariant but a temporal
\* property, violated as one, and its stuttering step is dumped.
\* options: -dump states
VARIABLE x
Init == x = 0
Next == x' = x
Prop == [](LET A == x' = x IN x = 1)
Enabled == [](LET A == x' = x IN ENABLED A)
====
INIT Init
NEXT Next
PROPERTY Prop Enabled
