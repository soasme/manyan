---- MODULE coverage_argument_used ----
(* An argument that is a bound name counts when the operator first uses it,
   once a call, as TLC: not at a call that stops before the use, nor for an
   unused parameter; a parameter passed on counts its caller's argument too. *)
\* options: -coverage 1
EXTENDS Naturals
VARIABLES s, m

Init == s = 0 /\ m = 0
Stops(i) == m = 0 /\ m' = i + i
Passed(j) == m = 0 /\ m' = j
Passes(i) == Passed(i)
Early(i) == i > 0 /\ Passed(i)
Unused(i) == m = 0 /\ m' = 1
RECURSIVE Sum(_, _)
Sum(i, n) == IF n = 0 THEN i ELSE Sum(n, n - 1) + i
Next == \E i \in 1..2 :
           /\ s < 2
           /\ s' = s + 1
           /\ \/ Stops(i)
              \/ Passes(i)
              \/ Early(i)
              \/ Unused(i)
              \/ m' = Sum(i, 2)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
