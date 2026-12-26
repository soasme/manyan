---- MODULE init_without_next_no_state ----
\* INIT without NEXT over no initial state: nothing needs a next state, so
\* TLC finds no error (#834).
VARIABLE door
Init == door \in {d \in {1} : d # 1}
====
INIT Init
