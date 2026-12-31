---- MODULE constant_function_kept ----
(* A constant function over a filtered record set is computed once, as TLC keeps
   it: its filter prints once per element (#1888). *)
EXTENDS Naturals, TLC
VARIABLE z
F == [x \in {r \in [a : {1,2}] : PrintT(r) /\ r.a = 1} |-> 1]
Init == z = F
Next == z' = z /\ PrintT(F[[a |-> 2]])
====
INIT Init
NEXT Next
