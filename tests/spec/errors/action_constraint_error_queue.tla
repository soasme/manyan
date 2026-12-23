---- MODULE action_constraint_error_queue ----
\* After an error in an ACTION_CONSTRAINT TLC counts the states left on its
\* queue, not none as after a state constraint's (#214).
EXTENDS Integers
VARIABLE x
Init == x \in 1..8
Next == x' = x + 1
C == IF x' = 3 THEN CHOOSE j \in Nat : FALSE ELSE TRUE
====
INIT Init
NEXT Next
ACTION_CONSTRAINT C
