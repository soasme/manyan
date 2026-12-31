\* options: -workers 1 -continue
---- MODULE continue_next_error_property_stack ----
\* As continue_next_error_property, where the state meets two nodes of the
\* tableau anew, so that TLC's graph fails again as it adds the state again
\* for the call stack: it prints that stack before the error's second report
\* (#2015).
EXTENDS Integers
VARIABLE x
Init == x \in 0..1
Next == x' \in {0, 1} /\ <<1>> \in STRING
Spec == Init /\ [][Next]_x
Prop == ~(\A k \in {0, 1} : <>(x # k))
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
