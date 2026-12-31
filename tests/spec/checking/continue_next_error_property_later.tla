\* options: -workers 1 -continue
---- MODULE continue_next_error_property_later ----
\* As continue_next_error_property, on a state that is not initial: TLC's
\* graph meets it with the nodes of the tableau the states before it reach
\* it with (#2015).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3 /\ (x = 1 => <<1>> \in STRING)
Spec == Init /\ [][Next]_x
Prop == \A k \in {0, 1} : x = k ~> x = 1 - k
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
