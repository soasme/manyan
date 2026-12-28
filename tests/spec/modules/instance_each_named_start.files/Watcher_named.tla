---- MODULE Watcher_named ----
VARIABLE state
First == state = "shut"
Behaviour == First /\ [][state' = "open"]_state
====
