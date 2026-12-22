---- MODULE Suffices ----
\* open: Bad_11 Cases2_13 PickBad_12
\* SUFFICES e: the step claims e => the goal, the steps after it and their
\* QED prove e, of the context of SUFFICES ASSUME, and the goal follows.
\* Bad's e does not give its goal (p = 3). CASE p proves the goal, p
\* assumed: Cases2's case p = 2 is false. PICK x \in S : p claims
\* \E x \in S : p, the steps after it of such an x: PickBad's is false.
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
THEOREM Cases == \A p \in {1, 2, 3} : p # 2 => p = 1 \/ p = 3
<1>1. SUFFICES ASSUME NEW p \in {1, 2, 3}, p # 2 PROVE p = 1 \/ p = 3
  OBVIOUS
<1>2. CASE p = 1
  OBVIOUS
<1>3. CASE p = 3
  OBVIOUS
<1> QED
  BY <1>2, <1>3
THEOREM Cases2 == \A p \in {1, 2, 3} : p = 1 \/ p = 3
<1>1. SUFFICES ASSUME NEW p \in {1, 2, 3} PROVE p = 1 \/ p = 3
  OBVIOUS
<1>2. CASE p = 1
  OBVIOUS
<1>3. CASE p = 2
  OBVIOUS
<1> QED
  BY <1>2, <1>3
THEOREM Pick == \A S : (\E y \in S : y = 3) => 3 \in S
<1>1. SUFFICES ASSUME NEW S, \E y \in S : y = 3 PROVE 3 \in S
  OBVIOUS
<1>2. PICK y \in S : y = 3
  OBVIOUS
<1>3. y \in S
  OBVIOUS
<1> QED
  BY <1>3
THEOREM PickBad == \A S : (\E y \in S : y = 3) => 3 \in S
<1>1. SUFFICES ASSUME NEW S, \E y \in S : y = 3 PROVE 3 \in S
  OBVIOUS
<1>2. PICK y \in S : y = 4
  OBVIOUS
<1> QED
  OBVIOUS
====
