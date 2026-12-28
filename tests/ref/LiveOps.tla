---- MODULE LiveOps ----
\* A temporal operator reached through an operator the module defines (Lt, Wf, Sf: its
\* arguments are formulas and an action, not values), through a LET operator (Local), and
\* directly (Direct): the same claims, each proved as tsem reads it.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Lt(F, G) == F ~> G
Wf(a) == WF_x(a)
Sf(a) == SF_x(a)
Direct == []<>(x = 1)
Via == Lt(x = 0, <>(x = 1))
Back == Lt(x = 1, x = 0 \/ <>(x = 0))
Stuck == Lt(x = 0, [](x = 0))
Weak == Wf(Next)
Strong == Sf(Next)
Local == LET F(a) == a = 1 IN []<>F(x)
LocalBad == LET F(a) == a = 2 IN []<>F(x)
====
