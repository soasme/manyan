---- MODULE replaced_constant_tlceval ----
\* What the definition that replaces K draws and prints inside TLCEval, TLC
\* keeps: it is not drawn again for K, so a stays in Pick. (#845)
EXTENDS Naturals, TLC
CONSTANT K
VARIABLE a
Pick == TLCEval(LET g == Print("pick", RandomElement(1..1000000)) IN {g})
Init == a \in K
Next == a' \in K
Safe == a \in Pick
====
INIT Init
NEXT Next
INVARIANT Safe
CONSTANT K <- Pick
