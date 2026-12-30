\* The same trace, stuck before its end: the property is violated (#1307).
---- MODULE queue_property_stuck_trace ----
\* options: -noGenerateSpecTE
EXTENDS Naturals, TLC
N == 1500
VARIABLE l
Init == l = 1
Next == l <= N /\ l # 1100 /\ l' = l + 1
Spec == Init /\ [][Next]_l
Matched == [](l <= N => [](TLCGet("queue") = 1 \/ l > N))
View == <<l>>
====
SPECIFICATION Spec
PROPERTY Matched
VIEW View
CHECK_DEADLOCK FALSE
