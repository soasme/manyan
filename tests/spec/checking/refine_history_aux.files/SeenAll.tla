---- MODULE SeenAll ----
EXTENDS Naturals, Sequences
VARIABLES seen, total
Init == seen = <<>> /\ total = 0
Next == Len(seen) < 3 /\ \E v \in 1..2 : seen' = Append(seen, v) /\ total' = total + v
Spec == Init /\ [][Next]_<<seen, total>>
====
