---- MODULE tlceval_definition_level ----
\* TLC never keeps what TLCEvalDefinition gives: the definition it names may
\* read TLCGet, so C is violated in the third state and y follows the level
\* (#1305).
EXTENDS TLC, TLCExt, Naturals
VARIABLES x, y
D == TLCGet("level")
K == TLCEvalDefinition("D")
f[n \in {1}] == TLCEvalDefinition("D")
I == INSTANCE tlceval_definition_level_w WITH v <- TLCEvalDefinition("D")
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = K
Spec == Init /\ [][Next]_<<x, y>>
P == PrintT(<<x, y, K, f[1], I!Same, TLCEvalDefinition("D")>>)
C == TLCEvalDefinition("D") < 3
====
SPECIFICATION Spec
INVARIANT P C
CHECK_DEADLOCK FALSE
