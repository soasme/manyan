---- MODULE Witness ----
\* open:
\* WITNESS e of \E x \in S : p claims e \in S, the steps after it prove p of
\* each x \in {e}: of one, of several, `e \in S`, and of \E x : p.
EXTENDS Naturals, TLAPS
THEOREM One == \A n \in Nat : \E m \in Nat : m = n
<1>1. TAKE n \in Nat
<1>2. WITNESS n
  OBVIOUS
<1> QED
  OBVIOUS
THEOREM Two == \A S : 1 \in S => \E x \in S, y \in S : x \in S /\ y \in S
<1>1. SUFFICES ASSUME NEW S, 1 \in S PROVE \E x \in S, y \in S : x \in S /\ y \in S
  OBVIOUS
<1>2. WITNESS 1 \in S, 1
  OBVIOUS
<1>3. 1 \in S
  OBVIOUS
<1> QED
  BY <1>3
THEOREM Any == \E x : x = 7
<1>1. WITNESS 7
<1> QED
  OBVIOUS
====
