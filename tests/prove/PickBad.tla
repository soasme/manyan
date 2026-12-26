---- MODULE PickBad ----
\* open: Each_11 Both_13 Pair_13
\* A PICK of what no pair meets leaves its step open, and a claim of the
\* second name that the PICK does not give leaves that step, of a tuple too.
\* The theorems are false.
EXTENDS Naturals, TLAPS
THEOREM Each == \A n \in Nat : n < 2
<1>1. PICK x \in {1}, y \in {2} : y < x
  OBVIOUS
<1> QED
  OBVIOUS
THEOREM Both == (\E x \in {1}, y \in {2} : x < y) => 1 = 2
<1>1. SUFFICES ASSUME \E x \in {1}, y \in {2} : x < y PROVE 1 = 2
  OBVIOUS
<1>2. PICK x \in {1}, y \in {2} : x < y
  BY <1>1
<1>3. y = 1
  BY <1>2
<1> QED
  BY <1>3
THEOREM Pair == ASSUME NEW S, NEW T PROVE (\E <<a, b>> \in S : a = b /\ a \in T) => T # {}
<1>1. SUFFICES ASSUME \E <<a, b>> \in S : a = b /\ a \in T PROVE T # {}
  OBVIOUS
<1>2. PICK <<a, b>> \in S : a = b /\ a \in T
  BY <1>1
<1>3. a # b
  BY <1>2
<1> QED
  BY <1>3
====
