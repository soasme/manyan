---- MODULE gate_weak ----
EXTENDS Naturals
\* 6000 states: weak fairness of Serve is not enough: the gate keeps closing.
VARIABLES c, open, d
vars == <<c, open, d>>
Init == c = 0 /\ open = FALSE /\ d = 0
Tick == c' = (c + 1) % 3000 /\ open' = ~open /\ d' = d
Serve == open /\ d' = 1 - d /\ UNCHANGED <<c, open>>
Spec == Init /\ [][Tick \/ Serve]_vars /\ WF_vars(Tick) /\ WF_vars(Serve)
Served == []<>(d = 1)
Ticks == []<>(c = 0)
Both == []<>(d = 0 /\ c = 2999)
====
SPECIFICATION Spec
PROPERTY Served
PROPERTY Ticks
PROPERTY Both
