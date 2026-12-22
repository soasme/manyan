---- MODULE Suffices ----
\* open: Bad_11
\* SUFFICES e: the step claims e => the goal, the steps after it and their
\* QED prove e, of the context of SUFFICES ASSUME, and the goal follows.
\* Bad's e does not give its goal (p = 3).
EXTENDS Naturals, TLAPS
THEOREM Plain == \A S, T : S \subseteq T => \A x \in S : x \in T
<1>1. SUFFICES ASSUME NEW S, NEW T, S \subseteq T, NEW x \in S PROVE x \in T
  OBVIOUS
<1>2. x \in T
  OBVIOUS
<1> QED
  BY <1>2
THEOREM Two == \A p \in {1, 2} : p # 1 => p = 2
<1>1. SUFFICES \A p \in {1, 2} : p = 1 \/ p = 2
  OBVIOUS
<1> QED
  OBVIOUS
THEOREM Bad == \A p \in {1, 2, 3} : p # 1 => p = 2
<1>1. SUFFICES \A p \in {1, 2, 3} : p \in {1, 2, 3}
  OBVIOUS
<1> QED
  OBVIOUS
====
