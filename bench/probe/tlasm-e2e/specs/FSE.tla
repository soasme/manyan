---- MODULE FSE ----
EXTENDS FiniteSetsExt, Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == /\ ReduceSet(LAMBDA a, b: a + b, {1,2,3}, 0) = 6
       /\ Quantify({1,2,3}, LAMBDA e: e > 1) = 2
       /\ SymDiff({1,2},{2,3}) = {1,3}
       /\ Choices({{1,2},{3}}) = {{1,3},{2,3}}
====
