\* options: -workers 1 -continue
---- MODULE alias_view_error_continue ----
\* With -continue, the error again is a plain line: printing threw none.
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = y
Al == [n |-> x]
V == <<IF x = 1 THEN Assert(FALSE, "boom") ELSE x, y>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
ALIAS Al
VIEW V
