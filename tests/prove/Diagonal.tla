---- MODULE Diagonal ----
\* open:
\* A diagonal argument: a WITNESS of the set `{z \in S : z \notin f[z]}`, and a
\* step that cites it with `f` of another step's `[x \in S |-> x]`.
EXTENDS TLAPS
THEOREM Cantor ==
  \A S, f : \E A \in SUBSET S : \A x \in S : f[x] # A
<1> SUFFICES ASSUME NEW S, NEW f
             PROVE  \E A \in SUBSET S : \A x \in S : f[x] # A
  OBVIOUS
<1> WITNESS { z \in S : z \notin f[z] } \in SUBSET S
<1> QED OBVIOUS
THEOREM NoSetContainsAllValues == \A S : \E x : x \notin S
<1>. SUFFICES ASSUME NEW S, \A x : x \in S PROVE FALSE
  OBVIOUS
<1>. DEFINE f == [x \in S |-> x]
<1>. ASSUME NEW A \in SUBSET S PROVE \E x \in S : f[x] = A
  <2>. WITNESS A \in S
  <2>. QED OBVIOUS
<1>. QED BY Cantor
====
