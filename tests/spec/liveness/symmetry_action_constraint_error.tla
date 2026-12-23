\* Liveness, checked up to an action constraint's error, evaluates the
\* constraint again; its error trace still ends in the step it failed on, as
\* TLC (#240).
---- MODULE symmetry_action_constraint_error ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, z
Init == x = 0 /\ z \in {s1, s2}
Step == x < 2 /\ x' = x + 1 /\ z' \in {s1, s2} \ {z}
Reset == x = 2 /\ x' = 0 /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_<<x, z>>
Sym == Permutations({s1, s2})
Prop == <>(x = 7)
A == x' <= 2 /\ (IF x = 1 THEN TLCGet(99) ELSE 0) = 0
====
CONSTANTS s1 = s1
 s2 = s2
SPECIFICATION Spec
SYMMETRY Sym
PROPERTY Prop
ACTION_CONSTRAINT A
