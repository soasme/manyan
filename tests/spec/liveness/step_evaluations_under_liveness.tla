---- MODULE step_evaluations_under_liveness ----
\* TLC evaluates ENABLED of an action twice in a state where it checks WF, SF or a <>[]:
\* a TLCSet counter in the action ends higher than the steps taken and evaluated once.
\* options: -workers 1
EXTENDS Naturals, TLC
VARIABLE light
ASSUME TLCSet(1, 0)
Start == light = "red"
Change == /\ light' = IF light = "red" THEN "green" ELSE "red"
          /\ TLCSet(1, TLCGet(1) + 1)
Cycle == Start /\ [][Change]_light /\ WF_light(Change)
GreenAgain == []<>(light = "green")
Tally == PrintT(TLCGet(1))
====
SPECIFICATION Cycle
PROPERTY GreenAgain
POSTCONDITION Tally
