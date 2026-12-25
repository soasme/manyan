---- MODULE difftrace_alias_sometimes_string ----
\* options: -difftrace
\* With -difftrace, a state whose ALIAS is not a record is diffed against the state before, not its alias.
EXTENDS Naturals
VARIABLES heat, door, timer
Start == heat = 0 /\ door = "open" /\ timer = 0
Shut == door = "open" /\ door' = "shut" /\ UNCHANGED <<heat, timer>>
Warm == door = "shut" /\ heat = 0 /\ heat' = 1 /\ UNCHANGED <<door, timer>>
Count == heat = 1 /\ timer < 2 /\ timer' = timer + 1 /\ UNCHANGED <<heat, door>>
Step == Shut \/ Warm \/ Count
Short == timer < 2
Brief == CASE heat = 0 -> [state |-> door] [] OTHER -> "cooking"
====
INIT Start
NEXT Step
INVARIANT Short
ALIAS Brief
