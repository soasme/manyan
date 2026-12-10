---- MODULE EnabledNot ----
\* ENABLED beneath a connective in a property: x stops at 3.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Stops == [](~ENABLED Next => x = 3)
Moves == []<>(ENABLED Next \/ x = 0)
====
