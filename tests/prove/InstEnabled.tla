---- MODULE InstEnabled ----
\* rejects: its meaning is not that of its flattened definitions: the instance of InstEnabledI
\* ENABLED under an instance that substitutes a variable: no flattening by
\* substitution means it (Specifying Systems §17.8).
VARIABLE y

I == INSTANCE InstEnabledI WITH x <- y

THEOREM I!CanStep => I!CanStep
  OBVIOUS
====
