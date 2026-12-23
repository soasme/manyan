---- MODULE unspecified_successor_temporal ----
\* After a successor that leaves y out, TLC adds the state to its temporal
\* checks, which stop at a finite counterexample there (#215).
VARIABLES x, y
Init == x \in {0, 1} /\ y = 0
Next == x' = x
Spec == Init /\ [][Next]_<<x, y>>
Prop == ~([]<>(x = 0) => TRUE)
====
SPECIFICATION Spec
PROPERTY Prop
