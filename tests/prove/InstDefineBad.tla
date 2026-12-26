---- MODULE InstDefineBad ----
\* open: T_12
\* InstDefine with Q \ {self} not known to be nonempty: the step that picks a member of
\* it is false, and the instance of the invariant at it does not close it.
EXTENDS Naturals, TLAPS
CONSTANT P
VARIABLE visited
Inv == \A Q \in SUBSET visited : Q # {} => \E p \in Q : p \in P
THEOREM T ==
  ASSUME Inv, NEW Q \in SUBSET visited, NEW self \in Q
  PROVE \E p \in Q \ {self} : p \in P
<1>. DEFINE QQ == Q \ {self}
<1>1. QQ \subseteq visited
  OBVIOUS
<1>2. PICK p \in QQ : p \in P
  BY <1>1 DEF Inv
<1> QED
  BY <1>2
====
