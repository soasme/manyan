---- MODULE nested_temporal_forms ----
\* Nested <> and [], a quantified leads-to and <>[] => []<>.
EXTENDS Naturals
VARIABLE phase
Init == phase = 1
Next == phase' = (phase % 4) + 1
Run == Init /\ [][Next]_phase /\ WF_phase(Next)
Deep == <>(phase = 2 /\ <>(phase = 4 /\ <>(phase = 1)))
Recur == []<>(phase = 3 /\ []<>(phase = 1))
PerItem == \A k \in {2, 4} : [](phase = k => <>(phase = k - 1))
Settles == <>[](phase < 4) => []<>(phase = 9)
Never == <>(phase = 3 /\ <>(phase = 7))
====
SPECIFICATION Run
PROPERTY Deep
PROPERTY Recur
PROPERTY PerItem
PROPERTY Settles
PROPERTY Never
