---- MODULE java_method_set_unnormalizable ----
\* As TLC: a set PrintT cannot normalize fails inside the Java method, which
\* reports it as an evaluation error, not as one TLC cannot fingerprint.
EXTENDS TLC
VARIABLE x
Init == x = 0 /\ PrintT({1 \in {1}, 2})
Next == UNCHANGED x
====
INIT Init
NEXT Next
