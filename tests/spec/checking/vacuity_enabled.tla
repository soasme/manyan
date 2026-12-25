\* options: -vacuity
\* semantics: TLC has no -vacuity
\* Terminating never fires: Work is enabled in each of the 3 states, and the
\* ENABLED in it does not make it do so. Idle1 is tried by the ENABLED of Guard
\* and is not a part of Next, so it is not warned of.
---- MODULE vacuity_enabled ----
EXTENDS Naturals
VARIABLES x, y
Work == x' = (x + 1) % 3 /\ y' = y
Terminating == ~ENABLED Work /\ UNCHANGED <<x, y>>
Idle1 == y = 7 /\ y' = 0 /\ x' = x
Idle2 == y = 0 /\ y' = 0 /\ x' = x
Idle == Idle1 \/ Idle2
Guard == y = 1 /\ ENABLED Idle /\ y' = 1 /\ x' = x
Next == Work \/ Terminating \/ Guard
Spec == x = 0 /\ y = 0 /\ [][Next]_<<x, y>>
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
