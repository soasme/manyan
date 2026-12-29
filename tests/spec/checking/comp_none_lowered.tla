---- MODULE comp_none_lowered ----
\* options: -comp -deadlock
(* No action lowers, so -comp stores a state as without it: the initial
   states, packed before that is known, are each found again. *)
EXTENDS Naturals
VARIABLES x, s

RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)

TypeOK == x \in 0..2 /\ s \in SUBSET {1, 2}
Init == x \in 0..2 /\ s \in SUBSET {1, 2}
Next == x' = Sum(x) % 3 /\ s' \in SUBSET {1, 2}
====
INIT Init
NEXT Next
INVARIANT TypeOK
