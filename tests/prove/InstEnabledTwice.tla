---- MODULE InstEnabledTwice ----
\* InstEnabled where a module is reached twice, so flattening would list its
\* definition twice: the extended modules are written in place, after the
\* instantiated module's ENABLED is twinned.
\* open:
EXTENDS InstTwiceA, InstTwiceB
I == INSTANCE InstEnabledN WITH v <- 0
THEOREM Goal == I!Moves => I!Moves
OBVIOUS
====
