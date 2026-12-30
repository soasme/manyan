---- MODULE constant_function_def_kept ----
(* The same of a function definition, its filter run once (#1888). *)
EXTENDS Naturals, TLC
VARIABLE z
F[x \in {r \in [a : {1,2}] : PrintT(r)}] == x.a
Init == z = F
Next == z' = z /\ PrintT(F[[a |-> 2]])
====
INIT Init
NEXT Next
