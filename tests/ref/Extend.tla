---- MODULE Extend ----
\* :> and @@: a function of one argument, and f @@ g, f's where both map.
EXTENDS Naturals, TLC
VARIABLE f
Cap == "a" :> 2 @@ "b" :> 3 @@ "a" :> 5
Init == f = [k \in {"a", "b"} |-> 0]
Next == \E k \in DOMAIN f : f[k] < Cap[k] /\ f' = (k :> f[k] + 1) @@ f
TypeOK == f \in [{"a", "b"} -> 0..3]
Within == \A k \in DOMAIN f : f[k] <= Cap[k]
====
