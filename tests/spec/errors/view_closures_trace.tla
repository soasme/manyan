\* The trace of a violation under a VIEW with a function and a filter over Nat
\* left out of it (#400).
\* semantics: TLC finds the violation and fails printing its trace.
\* no-coordinator: a worker in another process cannot hold a closure (#400)
---- MODULE view_closures_trace ----
EXTENDS Integers
VARIABLES price, big, day
Start == price = [n \in Nat |-> 3 * n] /\ big = {n \in Nat : n > 1} /\ day = 1
Step == day < 3 /\ day' = day + 1 /\ UNCHANGED <<price, big>>
Calendar == day
Cheap == price[day] < 9 /\ 2 \in big
====
INIT Start
NEXT Step
VIEW Calendar
INVARIANT Cheap
