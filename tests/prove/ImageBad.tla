---- MODULE ImageBad ----
\* open: Diagonal Opaque
\* False claims about an image stay open: a set `{x \in DOMAIN f : x \in f[x]}`
\* can be in the range, and a predicate that is never true can be true.
EXTENDS TLAPS
Range(f) == {f[x] : x \in DOMAIN f}
Hit(f, S) == S \in Range(f)
THEOREM Diagonal == \A f : {x \in DOMAIN f : x \in f[x]} \notin Range(f)
  BY DEF Range
THEOREM Opaque == ASSUME ~ \E f : Hit(f, {}) PROVE \E f : Hit(f, {})
  OBVIOUS
====
