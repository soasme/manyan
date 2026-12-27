---- MODULE tlceval_definition_strict ----
\* In TLA+ too C is violated in the third state: what TLCEvalDefinition reads
\* by name may be of the state (#1305).
\* options: -strict
EXTENDS TLC, TLCExt, Naturals
VARIABLES x, y
D == TLCGet("level")
K == TLCEvalDefinition("D")
f[n \in {1}] == TLCEvalDefinition("D")
I == INSTANCE tlceval_definition_strict_w WITH v <- TLCEvalDefinition("D")
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = K
Spec == Init /\ [][Next]_<<x, y>>
P == PrintT(<<x, y, K, f[1], I!Same, TLCEvalDefinition("D")>>)
C == TLCEvalDefinition("D") < 3
====
SPECIFICATION Spec
INVARIANT P C
CHECK_DEADLOCK FALSE
