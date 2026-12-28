---- MODULE Pick ----
\* open:
\* PICK of several: of their own sets, of one set, of no set, and of a tuple,
\* each name in the steps after it.
EXTENDS Naturals, TLAPS
THEOREM Two == (\E x \in {1}, y \in {2} : x < y) => 1 < 2
<1>1. SUFFICES ASSUME \E x \in {1}, y \in {2} : x < y PROVE 1 < 2
  OBVIOUS
<1>2. PICK x \in {1}, y \in {2} : x < y
  BY <1>1
<1>3. x = 1 /\ y = 2
  BY <1>2
<1> QED
  BY <1>3
THEOREM One == \A S : (\E a, b \in S : a # b) => \E c \in S : c \in S
<1>1. SUFFICES ASSUME NEW S, \E a, b \in S : a # b PROVE \E c \in S : c \in S
  OBVIOUS
<1>2. PICK a, b \in S : a # b
  BY <1>1
<1> QED
  BY <1>2
THEOREM Any == (\E x, y : x # y) => \E z, w : z # w
<1>1. SUFFICES ASSUME \E x, y : x # y PROVE \E z, w : z # w
  OBVIOUS
<1>2. PICK x, y : x # y
  BY <1>1
<1>3. WITNESS x, y
<1> QED
  BY <1>2
THEOREM Pair == ASSUME NEW S, NEW T PROVE (\E <<a, b>> \in S : a = b /\ a \in T) => T # {}
<1>1. SUFFICES ASSUME \E <<a, b>> \in S : a = b /\ a \in T PROVE T # {}
  OBVIOUS
<1>2. PICK <<a, b>> \in S : a = b /\ a \in T
  BY <1>1
<1>3. b \in T
  BY <1>2
<1> QED
  BY <1>3
====
