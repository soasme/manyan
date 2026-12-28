---- MODULE recursive_operator_parameter ----
\* As SANY, a definition whose last parameter is an operator differs in arity
\* from its RECURSIVE declaration, at the top or in a LET; one with an operator
\* before the last, as T's, does not (#1087).
EXTENDS Naturals
VARIABLE x
RECURSIVE R(_,_)
R(n, F(_)) == IF n = 0 THEN 0 ELSE R(n-1, F)
RECURSIVE T(_,_)
T(F(_), n) == n
V == LET RECURSIVE S(_)
         S(G(_,_)) == 0
     IN TRUE
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
