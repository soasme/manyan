---- MODULE Counter ----
EXTENDS Naturals
VARIABLE count, total
vars == <<count, total>>
Init == count = 0 /\ total = 0
Next == \/ total' = total + 1 /\ count' \in {count, count + 1} /\ count' <= 1
        \/ total' = total /\ count' = count - 1
Spec == Init /\ [][Next]_vars
====
