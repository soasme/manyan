\* options: -coverage 60 -deadlock
\* -coverage with functions defined in a LET, of an action and of an
\* invariant: as TLC, a recursive one's lines are under each reference to
\* it, and another's have none.
---- MODULE coverage_let_function ----
EXTENDS Naturals
VARIABLE k
Span == 0..3
Reaches(t) ==
  LET Up[n \in Span] == \/ n = 0
                        \/ \E m \in 0..(n-1) : Up[m] /\ k >= 0
  IN Up[t]
Init == k = 0
Step == /\ k < 3
        /\ Reaches(k)
        /\ LET Twice[n \in Span] == n * 2
               Total[n \in Span] == IF n = 0 THEN 0 ELSE Twice[n] + Total[n-1]
           IN /\ Total[k] >= 0
              /\ Twice[k] < 9
        /\ k' = k + 1
Sound == LET Down[n \in Span] == IF n = 0 THEN TRUE ELSE Down[n-1]
         IN Down[k]
====
INIT Init
NEXT Step
INVARIANT Sound
