---- MODULE tlcset_pause_off ----
\* TLCSet("pause", guard) is TRUE, and waits for Enter only where the guard
\* holds. (soasme/manyan#438)
EXTENDS Naturals, TLC
VARIABLE pos
Begin == pos = 3
Move == pos' = pos /\ TLCSet("pause", pos # 3)
ASSUME PrintT(<<TLCSet("pause", FALSE), "after">>)
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
