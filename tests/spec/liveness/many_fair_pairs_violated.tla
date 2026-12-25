---- MODULE many_fair_pairs_violated ----
\* As many_fair_pairs without the first pair: TLC's counterexample.
EXTENDS Naturals
CONSTANT N
VARIABLE loc
Init == loc = 0
Next == \/ loc = 0 /\ \E l \in 1..(2*N-1) : loc' = l
        \/ loc # 0 /\ loc' = 0
Spec == Init /\ [][Next]_loc /\ WF_loc(Next)
Goal == (\A i \in 1..N-1 : []<>(loc = 2*i) => []<>(loc = 2*i+1))
        => [](loc = 0 => <>(loc = 1))
====
CONSTANT N = 13
SPECIFICATION Spec
PROPERTY Goal
