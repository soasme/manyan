---- MODULE InstEnabled ----
\* ENABLED in an instantiated module, read as §17.8 does: `v'` is a value of
\* its own, apart from what `v` stands for, so `I!Moves` is TRUE though
\* `ENABLED (0' # 0)` is not. No step proves an ENABLED, so Goal assumes it.
\* open:
I == INSTANCE InstEnabledN WITH v <- 0
THEOREM Goal == I!Moves => I!Moves
OBVIOUS
====
