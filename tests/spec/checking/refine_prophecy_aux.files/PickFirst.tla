---- MODULE PickFirst ----
VARIABLES chosen, out
Init == chosen \in {1, 2} /\ out = 0
Next == out = 0 /\ out' = chosen /\ UNCHANGED chosen
Spec == Init /\ [][Next]_<<chosen, out>>
====
