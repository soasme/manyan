---- MODULE Image ----
\* open:
\* A step on an operator no DEF opens, under a quantifier, and a diagonal set out of an image.
EXTENDS TLAPS
Range(f) == {f[x] : x \in DOMAIN f}
Hit(f, S) == S \in Range(f)
THEOREM Diagonal == \A f : {x \in DOMAIN f : x \notin f[x]} \notin Range(f)
  BY DEF Range
THEOREM Opaque == ASSUME ~ \E f : Hit(f, {}) PROVE \A f : ~Hit(f, {})
  OBVIOUS
====
