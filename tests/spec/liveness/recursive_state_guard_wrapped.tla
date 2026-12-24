---- MODULE recursive_state_guard_wrapped ----
\* A RECURSIVE temporal operator whose guard needs a state never ends: TLC's
\* Java stack overflows as it builds the tableau.
EXTENDS Naturals
VARIABLE fuel
RECURSIVE Countdown(_)
Countdown(left) == IF left = 0 THEN <>(fuel = 0) ELSE Countdown(left - 1)
Start == fuel = 2
Burn == fuel > 0 /\ fuel' = fuel - 1
Trip == Start /\ [][Burn]_fuel /\ WF_fuel(Burn)
Twice(x) == Countdown(x)
Arrives == [](fuel >= 0) /\ Twice(fuel)
====
SPECIFICATION Trip
PROPERTY Arrives
CHECK_DEADLOCK FALSE
