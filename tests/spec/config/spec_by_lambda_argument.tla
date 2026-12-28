---- MODULE spec_by_lambda_argument ----
\* A LAMBDA argument, and a part that uses none of the arguments. (soasme/manyan#382)
EXTENDS Naturals
VARIABLE floor
Ground == floor = 0
Ride == floor' = (floor + 1) % 4
Ap(h(_)) == h(0)
Lift == Ap(LAMBDA z : Ground /\ [][Ride]_floor /\ WF_floor(Ride))
====
SPECIFICATION Lift
