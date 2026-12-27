\* Simulating with a temporal property, TLC evaluates the fairness actions
\* and ENABLED on each state and step of a behavior as it reaches it: what
\* they print shows the order, and what they draw the later behaviors.
\* options: -simulate num=8 -depth 3 -seed 2
---- MODULE simulate_liveness_draws ----
EXTENDS Naturals, TLC
VARIABLE x
Walk == x' = (x + 1) % 7
Leap == PrintT(<<"e", x>>) /\ x' = RandomElement(0..6) /\ PrintT(<<"l", x, x'>>)
Next == Walk \/ Leap
Spec == x = 0 /\ [][Next]_x /\ WF_x(Leap)
Home == []<>(x = 4)
====
SPECIFICATION Spec
PROPERTY Home
