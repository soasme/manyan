---- MODULE SpecFalseFair ----
\* TLC splits the SPECIFICATION at /\ before it reads a part (processConfigSpec), so
\* F, a conjunct of the specification that is constant FALSE
\* (\E i \in {} : WF_x(Next)), is a temporal conjunct of it, not its initial predicate:
\* the states are those of Init and Next, and a FALSE F leaves no behavior,
\* so the property holds (a TRUE F leaves it, and it is violated). #550
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
F == \E i \in {} : WF_x(Next)
Spec == Init /\ [][Next]_x /\ F
P == [](x = 0)
====
