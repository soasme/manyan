---- MODULE InstEnabledTwiceBad ----
\* InstEnabledTwice's false twin: only Goal is open
\* open: Goal
EXTENDS InstTwiceA, InstTwiceB
I == INSTANCE InstEnabledN WITH v <- 0
THEOREM Goal == ~I!Moves
OBVIOUS
====
