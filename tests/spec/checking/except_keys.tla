---- MODULE except_keys ----
\* f' = [f EXCEPT ![k] = e] in an action constraint, of functions of string
\* keys that are not the same values: of the second step's three, the
\* constraint keeps the one of f's keys and values, not one of other keys
\* or of another value.
EXTENDS Naturals, TLC
VARIABLES f, n
Init == f = [s \in {"a", "b"} |-> 0] /\ n = 0
Next == \/ n = 0 /\ n' = 1 /\ f' = ("a" :> 1 @@ "b" :> 0)
        \/ n = 1 /\ n' = 2 /\ f' \in {"a" :> 1 @@ "c" :> 1, "a" :> 1 @@ "b" :> 1, "a" :> 2 @@ "b" :> 1}
        \/ n = 2 /\ UNCHANGED <<f, n>>
Kept == /\ n = 0 => f' = [f EXCEPT !["a"] = 1]
        /\ n = 1 => f' = [f EXCEPT !["b"] = 1]
====
INIT Init
NEXT Next
ACTION_CONSTRAINT Kept
