---- MODULE step_evaluations_under_eventually_always ----
\* The negation of []<>ENABLED A is <>[]~ENABLED A: TLC evaluates the ENABLED twice in a state, as for WF.
\* options: -workers 1
EXTENDS Naturals, TLC
VARIABLE light
ASSUME TLCSet(1, 0)
Start == light = "red"
Change == /\ light' = IF light = "red" THEN "green" ELSE "red"
          /\ TLCSet(1, TLCGet(1) + 1)
Cycle == Start /\ [][Change]_light
Always == []<>(ENABLED <<Change>>_light \/ light = "red")
Tally == PrintT(TLCGet(1))
====
SPECIFICATION Cycle
PROPERTY Always
POSTCONDITION Tally
