---- MODULE InstDefine ----
\* open:
\* A step instantiates the invariant's `\A Q \in SUBSET visited` at a term the proof
\* DEFINEs (Termination's Invariant2, <5>4), and `grind` is given that term.
EXTENDS Naturals, TLAPS
CONSTANT P
VARIABLE visited
Inv == \A Q \in SUBSET visited : Q # {} => \E p \in Q : p \in P
THEOREM T ==
  ASSUME Inv, NEW Q \in SUBSET visited, NEW self \in Q, Q \ {self} # {}
  PROVE \E p \in Q \ {self} : p \in P
<1>. DEFINE QQ == Q \ {self}
<1>1. QQ \subseteq visited
  OBVIOUS
<1>2. PICK p \in QQ : p \in P
  BY <1>1 DEF Inv
<1> QED
  BY <1>2
====
