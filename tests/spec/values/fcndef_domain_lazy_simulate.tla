\* options: -simulate num=2 -depth 3
---- MODULE fcndef_domain_lazy_simulate ----
\* The domain of a function definition applied is computed as TLC
\* computes the function to apply it, with KeepLazy, before the argument:
\* a function constructor in it stays lazy, so DOMAIN needs only its
\* domain, and CASE FALSE -> 1 is never evaluated (model-checker-hardening
\* manyan-022).
EXTENDS Integers, Sequences
VARIABLE x
V == IF 1 \in DOMAIN [u \in {2} |-> CASE FALSE -> <<1>>] THEN <<1>> ELSE <<1, 2, 3>>
LenOf(s) == LET r[t \in {s}] == Len(t) IN r[s]
F(n) == LET f[k \in 0..n] == k IN f[n]
Init == x = <<LET r[t \in {V}] == Len(t) IN r[<<1, 2, 3>>], LenOf(V), F(IF V = <<1>> THEN 0 ELSE 2)>>
Next == UNCHANGED x
====
INIT Init
NEXT Next
