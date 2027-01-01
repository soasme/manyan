\* options: -workers 1
---- MODULE alias_view_error_outside ----
\* An invariant broken by a successor outside the CONSTRAINT, which the VIEW
\* fails on: TLC prints it by its ALIAS record (#1640).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 1
Con == x <= 0
Al == [a |-> x]
V == IF x = 1 THEN 1 \div 0 ELSE x
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
CONSTRAINT Con
ALIAS Al
VIEW V
