---- MODULE TupleBad ----
\* open: Enum Cross
\* A part that the set does not give leaves the theorem open. Both are false.
EXTENDS Naturals, TLAPS
THEOREM Enum == \A t \in {<<1, 2>>} : t[2] = 1
  OBVIOUS
THEOREM Cross == \A t \in {1} \X {2} : t[1] = 2
  OBVIOUS
====
