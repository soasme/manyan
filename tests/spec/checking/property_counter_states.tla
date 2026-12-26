---- MODULE property_counter_states ----
\* A counter under [] and <> is read for each state as the search comes to
\* it, not as the search ends.
\* options: -workers 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = IF x < 5 THEN x + 1 ELSE x
Prop == []<>(TLCGet("generated") > 8 \/ x < 3)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
====
SPECIFICATION Spec
PROPERTY Prop
