---- MODULE spec_by_operator_argument ----
\* A SPECIFICATION built by an operator argument is split as TLC. (soasme/manyan#382)
EXTENDS Naturals
VARIABLE floor
Ground == floor = 0
Ride == floor' = (floor + 1) % 4
Both(p, q) == p /\ q
Assemble(glue(_, _)) == glue(Ground, [][Ride]_floor)
Lift == Assemble(Both)
====
SPECIFICATION Lift
