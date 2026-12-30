---- MODULE lower_infer_mixed ----
\* y is a string, then a record: no layout holds both, so -comp infers
\* none, lowers nothing, and the engine checks the model.
EXTENDS Integers
VARIABLES x, y
Init == x \in 0 .. 1 /\ y = IF x = 0 THEN "none" ELSE [v |-> 0]
Next == x < 3 /\ x' = x + 1 /\ y' = [v |-> x']
Below == x < 3
====
INIT Init
NEXT Next
INVARIANT Below
