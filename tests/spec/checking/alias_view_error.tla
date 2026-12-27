\* options: -workers 1
---- MODULE alias_view_error ----
\* TLC prints a successor the VIEW fails on by its ALIAS record (#1378).
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = y
Al == [n |-> x]
V == <<IF x = 1 THEN 1 + TRUE ELSE x, y>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ALIAS Al
VIEW V
