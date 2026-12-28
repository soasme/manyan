---- MODULE queue_property_long_trace ----
\* A trace check's property reads TLCGet("queue"), which a state not yet
\* expanded has none of: checked during the search, it failed a trace that
\* matches (etcd's Traceetcdraft, #1307).
EXTENDS Naturals, TLC
N == 1500
VARIABLE l
Init == l = 1
Next == l <= N /\ l' = l + 1
Spec == Init /\ [][Next]_l
Matched == [](l <= N => [](TLCGet("queue") = 1 \/ l > N))
View == <<l>>
====
SPECIFICATION Spec
PROPERTY Matched
VIEW View
CHECK_DEADLOCK FALSE
