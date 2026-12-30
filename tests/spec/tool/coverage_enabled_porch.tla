---- MODULE coverage_enabled_porch ----
\* An invariant's ENABLED counts the UNCHANGED conjuncts it goes through
\* (#1836, mc suites' case).
\* options: -coverage 1
VARIABLES lamp, door
Init == lamp = "off" /\ door = "shut"
Idle == /\ UNCHANGED lamp
        /\ UNCHANGED <<door>>
CanIdle == ENABLED Idle
====
INIT Init
NEXT Idle
INVARIANT CanIdle
