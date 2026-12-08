---- MODULE counterexample_subset_written ----
\* A simulated behavior's counterexample prints its states as the behavior
\* made them: SUBSET S as written, not enumerated.
\* options: -simulate num=1 -depth 5 -seed 216 -dumpTrace json trace.json
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = SUBSET (1..7) /\ y = 0
Next == y' = 1 - y /\ x' = x
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Prop == <>(y = 2)
====
SPECIFICATION Spec
PROPERTY Prop
