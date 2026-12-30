\* options: -workers 1
---- MODULE alias_view_error_kept ----
\* An ALIAS that keeps one variable of an initial state as it is, not all of
\* them: TLC still prints the successor the VIEW fails on (#1635).
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = y
Al == [y |-> y]
V == <<IF x = 1 THEN 1 \div 0 ELSE x, y>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ALIAS Al
VIEW V
