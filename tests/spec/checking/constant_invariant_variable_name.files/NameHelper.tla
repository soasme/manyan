---- MODULE NameHelper ----
EXTENDS Naturals
Range(f) == { f[x] : x \in DOMAIN f }
Inc(x) == x + 1
Twice(n) == LET x == n IN x + x
Pick(n) == CHOOSE x \in {n} : TRUE
Image(f) == { f[y] : y \in DOMAIN f }
====
