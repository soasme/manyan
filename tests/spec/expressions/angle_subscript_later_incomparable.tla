---- MODULE angle_subscript_later_incomparable ----
\* ENABLED <<Step>>_v compares v up to its first difference, as TLC. (#858)
EXTENDS Naturals
VARIABLES g, i
v == <<g, i>>
Init == g = 0 /\ i = 10
Step == g < 2 /\ g' = g + 1 /\ i' = IF g = 0 THEN 10 ELSE "x"
Next == Step
P == g < 2 => ENABLED <<Step>>_v
====
INIT Init
NEXT Next
INVARIANT P
CHECK_DEADLOCK FALSE
