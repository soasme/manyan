---- MODULE view_sums_members ----
\* Under a VIEW, sets and functions whose members sum alike are two states.
EXTENDS Naturals
VARIABLES s, f
Init == s = {} /\ f = [a |-> {}]
Step ==
  \/ (s' = {1, 4} /\ f' = [a |-> {1, 4}])
  \/ (s' = {2, 3} /\ f' = [a |-> {2, 3}])
  \/ (s' = {{1}, {4}} /\ f' = [a |-> {{1}, {4}}])
  \/ (s' = {{2}, {3}} /\ f' = [a |-> {{2}, {3}}])
  \/ (s' = {<<1>>, <<4>>} /\ f' = [a |-> {<<1>>}])
  \/ (s' = {<<2>>, <<3>>} /\ f' = [a |-> {<<4>>}])
Next == s = {} /\ Step
vars == <<s, f>>
====
INIT Init
NEXT Next
VIEW vars
CHECK_DEADLOCK FALSE
