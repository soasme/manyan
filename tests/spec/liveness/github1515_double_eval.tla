------------------------ MODULE github1515_double_eval -----------------------
\* SANY's test model Github1515DoubleEval (tlaplus#1515): TLC evaluates the
\* constant argument of the function application in the property once, as
\* it translates the property into its tableau, so "ARG-EVALUATED" prints
\* once.
EXTENDS Naturals, TLC

VARIABLE pc

F == [i \in Nat |-> FALSE]

Init == pc = 0
Next == UNCHANGED pc
Spec == Init /\ [][Next]_pc

Prop == F[IF PrintT("ARG-EVALUATED") THEN 2 ELSE 3] ~> FALSE
============================================================================
SPECIFICATION Spec
PROPERTY Prop
