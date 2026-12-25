---- MODULE ConstrainedParts ----
\* A property's conjuncts, each checked as TLC checks it alone, through the
\* definitions that name them: a state predicate at each initial state, []P
\* at each state found and [][A]_v on each step. No behavior of the graph is
\* fair (ConstrainedFair), so none violates them.
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 7}
Leave == x' = 9
Next == x' = 1 - x \/ Leave
Spec == Init /\ [][Next]_x /\ WF_x(Leave)
Small == x < 5
NotOne == [](x # 1)
Not5 == [](x # 5)
Stay == [][x' = x \/ x' = 9]_x
States == Not5 /\ NotOne
Steps == Not5 /\ (Not5 /\ Stay)
Kept == Not5 /\ [](x # 6)
Zero == x \in {0, 7}
NotZero == x # 0
NotSeven == x # 7
NotOneNow == x # 1
Mixed == Zero /\ Not5 /\ NotZero
Each == \A i \in {1, 5} : [](x # i)
EachNow == \A i \in {0, 5} : x # i
AllStay == Not5 /\ \A i \in {9} : [][x' = i]_x
Never == FALSE
\* Not parts to TLC, which looks for a fair behavior and finds none.
Nested == [](Not5 /\ NotOne)
Avoided == ~<>(x = 1)
\* Nor these, though their constant side decides them (#471).
Implied == TRUE => NotOne
Chosen == IF TRUE THEN NotOne ELSE Not5
====
