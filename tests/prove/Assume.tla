---- MODULE Assume ----
\* open: Wrong
\* ASSUME ... PROVE, read as the claim it makes: NEW x \in S as
\* \A x \in S, NEW x as \A x, each other assumption an implication.
\* Wrong is false (S = {0}); a step whose proof has steps is left open,
\* and a theorem whose proof has steps is not read.
EXTENDS Naturals, TLAPS
THEOREM Sub == ASSUME NEW S, NEW T, S \subseteq T, NEW x \in S PROVE x \in T
  OBVIOUS
THEOREM Wrong == ASSUME NEW S, NEW x \in S PROVE x # 0
  OBVIOUS
THEOREM Nested == \A p \in {1, 2} : p # 1 => p = 2
<1>1. ASSUME NEW p \in {1, 2}, p # 1 PROVE p = 2
  <2>1. p \in {1, 2}
    OBVIOUS
  <2> QED
    BY <2>1
<1>2. ASSUME NEW p \in {1, 2}, p # 1 PROVE p = 2
  OBVIOUS
<1> QED
  BY <1>2
THEOREM Skipped == ASSUME NEW S, NEW x \in S PROVE x \in S
<1>1. x \in S
  OBVIOUS
<1> QED
  BY <1>1
====
