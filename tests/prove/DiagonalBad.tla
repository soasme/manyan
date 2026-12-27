---- MODULE DiagonalBad ----
\* open: Onto_1_u2_qed Nonempty_1_qed
\* The diagonal set is not every function's value, and `Cantor` does not give a
\* member of each set.
EXTENDS TLAPS
THEOREM Cantor ==
  \A S, f : \E A \in SUBSET S : \A x \in S : f[x] # A
<1> SUFFICES ASSUME NEW S, NEW f
             PROVE  \E A \in SUBSET S : \A x \in S : f[x] # A
  OBVIOUS
<1> WITNESS { z \in S : z \notin f[z] } \in SUBSET S
<1> QED OBVIOUS
THEOREM Onto ==
  \A S, f : \E A \in SUBSET S : \A x \in S : f[x] = A
<1> SUFFICES ASSUME NEW S, NEW f
             PROVE  \E A \in SUBSET S : \A x \in S : f[x] = A
  OBVIOUS
<1> WITNESS { z \in S : z \notin f[z] } \in SUBSET S
<1> QED OBVIOUS
THEOREM Nonempty == \A S : \E x : x \in S
<1>. SUFFICES ASSUME NEW S PROVE \E x : x \in S
  OBVIOUS
<1>. QED BY Cantor
====
