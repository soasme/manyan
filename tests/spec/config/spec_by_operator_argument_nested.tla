---- MODULE spec_by_operator_argument_nested ----
\* An operator argument applied to its own result, in a LET. (soasme/manyan#382)
EXTENDS Naturals
VARIABLE floor
Ground == floor = 0
Ride == floor' = (floor + 1) % 4
Itself(formula) == formula
Lift == LET twice(h(_), arg) == h(h(arg))
        IN  twice(Itself, Ground /\ [][Ride]_floor)
====
SPECIFICATION Lift
