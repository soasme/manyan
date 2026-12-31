\* options: -workers 4 -memory 1000M
\* oracle options: -workers 4
\* needs: fork
\* needs: shared memory
\* #2009: four workers check four properties of 1.1 million states in 1000 MB
\* (the runner's own bound), where one worker takes 590 MB. Each worker's
\* decoded states, the claim table and a product each for the properties took
\* 1900 MB on main.
---- MODULE liveness_memory ----
EXTENDS Naturals
CONSTANT MaxBeanCount
VARIABLE can

Can == [black : 0..MaxBeanCount, white : 0..MaxBeanCount]
Init == can \in {c \in Can : c.black + c.white \in 1..MaxBeanCount}
BeanCount == can.black + can.white

Next ==
    \/ can.white >= 2 /\ BeanCount > 1 /\ can' = [can EXCEPT !.black = @ + 1, !.white = @ - 2]
    \/ can.black >= 2 /\ can' = [can EXCEPT !.black = @ - 1]
    \/ can.black >= 1 /\ can.white >= 1 /\ can' = [can EXCEPT !.black = @ - 1]
    \/ BeanCount = 1 /\ UNCHANGED can

EventuallyTerminates == <>(ENABLED (BeanCount = 1 /\ UNCHANGED can))
MonotonicDecrease == [][BeanCount' < BeanCount]_can
LoopInvariant == [][can.white % 2 = 0 <=> can'.white % 2 = 0]_can
TerminationHypothesis ==
    IF can.white % 2 = 0
    THEN <>(can.black = 1 /\ can.white = 0)
    ELSE <>(can.black = 0 /\ can.white = 1)

Spec == Init /\ [][Next]_can /\ WF_can(Next)
====
CONSTANTS MaxBeanCount = 1500
SPECIFICATION Spec
PROPERTY EventuallyTerminates MonotonicDecrease LoopInvariant TerminationHypothesis
