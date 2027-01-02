---- MODULE ActCdotBadFun ----
\* ActCdotBadFact with a recursive function (Count) that Next reads as well: beside a recursive operator the function is not carried to
\* the search's depth (`Core.cdot` asks Kinds.enab or Kinds.flat), so the module is not of the fragment: not proved.
EXTENDS Naturals
VARIABLE x
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Count[n \in Nat] == IF n = 0 THEN 0 ELSE Count[n - 1] + 1
Inc == x' = x + 1
Init == x = Fact(0) - 1
Next == ((x' = x + Fact(1)) \cdot Inc) /\ x < Count[4]
Spec == Init /\ [][Next]_x
====
