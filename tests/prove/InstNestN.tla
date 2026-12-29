---- MODULE InstNestN ----
VARIABLE y
K == INSTANCE InstNestK WITH z <- y
NInit == K!KInit
====
