---- MODULE InstEnabledSplice ----
\* InstEnabled through EXTENDS: the module with the instance is written in
\* place, after the instantiated module's ENABLED is twinned.
\* open:
EXTENDS InstEnabledMid
THEOREM Goal == I!Moves => I!Moves
OBVIOUS
====
