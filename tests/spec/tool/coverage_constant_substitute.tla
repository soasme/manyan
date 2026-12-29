---- MODULE coverage_constant_substitute ----
\* A constant operator substituted by an unnamed INSTANCE is counted once a
\* state in an invariant, however often it is read, as TLC counts it (#1579).
\* options: -coverage 1
EXTENDS Naturals
CONSTANTS A, B
V == {A, B}
VARIABLES s, c
INSTANCE M
Init == s \in V /\ c \in V
Next == s' = c /\ c' = s
====
CONSTANTS A = A
  B = B
INIT Init
NEXT Next
INVARIANT T
