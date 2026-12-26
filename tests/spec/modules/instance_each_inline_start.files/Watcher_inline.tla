---- MODULE Watcher_inline ----
VARIABLE state
Opens == state = "shut" /\ state' = "open"
Behaviour == state = "shut" /\ [][Opens]_state /\ \A n \in {1, 2} : WF_state(Opens)
====
