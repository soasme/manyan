---- MODULE select_lazy_function_field ----
\* A field of a function with a domain of strings, built lazily. (#1871)
VARIABLE x
F(v) == v.a
Mk(n) == [s |-> [h \in {"a", "b"} |-> n]]
Init == x = F(Mk(1)["s"])
Next == UNCHANGED x
P == x = 1 /\ \A n \in {2} : F(Mk(n)["s"]) = 2
====
INIT Init
NEXT Next
INVARIANT P
