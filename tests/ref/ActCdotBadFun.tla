---- MODULE ActCdotBadFun ----
\* As ActCdotBadFact, and the module reads a recursive function too (Count): the names stand for what an environment of the
\* search's depth gives them, the function raised to it by the search's world (EnvRep.blind), so manyan-sem proof covers it.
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
