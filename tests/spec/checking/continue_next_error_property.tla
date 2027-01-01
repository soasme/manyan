\* options: -workers 1 -continue
---- MODULE continue_next_error_property ----
\* With -continue, a temporal property and an error in Next, TLC reports the
\* error three times: as it expands the state, as its graph of the property's
\* tableau adds the state again (the state's stuttering step meets a node it
\* has not met the state with, and the state is done), and as it replays the
\* step for the call stack (#2015).
EXTENDS Integers
VARIABLE x
Init == x \in 0..1
Next == x' \in {0, 1} /\ <<1>> \in STRING
Spec == Init /\ [][Next]_x
Prop == x = 0 => <>(x = 1)
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
