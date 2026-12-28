---- MODULE tlceval_definition_oparg ----
\* TLC's level bound passes over an operator given as an argument, so it
\* computes what applies it as it starts, and TLCEvalDefinition fails then,
\* with no checker to look the name up in: nothing is kept, and C is violated
\* in the third state (#1330).
EXTENDS TLC, TLCExt, Naturals
VARIABLE x
D == TLCGet("level")
F(Op(_)) == Op(1)
G(n) == TLCEvalDefinition("D")
K == F(G)
L == F(LAMBDA n : TLCEvalDefinition("D"))
f[n \in {1}] == F(G)
I == INSTANCE tlceval_definition_oparg_w WITH v <- F(G)
Init == x = 0
Next == x < 4 /\ x' = x + 1
P == PrintT(<<x, K, L, f[1], I!Same>>)
C == F(G) < 3
====
INIT Init
NEXT Next
INVARIANT P C
CHECK_DEADLOCK FALSE
