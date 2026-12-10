---- MODULE ConstrainedFair ----
\* Where constraints keep states out, a behavior of the graph need not be
\* fair: Leave is always ENABLED, and only leaves Small, so no behavior of
\* the graph is fair. TLC still checks [][A]_v on each step it finds and
\* []P at each state: Stay fails on the step 0 -> 1, NotOne at x = 1,
\* both in Small.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Leave == x' = 9
Next == x' = 1 - x \/ Leave
Spec == Init /\ [][Next]_x /\ WF_x(Leave)
Small == x < 5
Stay == [][x' = x \/ x' = 9]_x
NotOne == [](x # 1)
Not5 == [](x # 5)
Never9 == [](x # 9)
Ends == <>(x = 9)
====
