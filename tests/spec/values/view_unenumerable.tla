---- MODULE view_unenumerable ----
\* (#1221) A variable the VIEW leaves out holds sets that cannot be
\* enumerated: TLC checks the model and prints them in the trace.
\* options: -noGenerateSpecTE
EXTENDS Naturals
VARIABLES x, u, w
Init == x = 0 /\ u = STRING /\ w = {<<1, Nat>>, <<2, [a : Nat]>>}
Next == x < 3 /\ x' = x + 1 /\ u' = u /\ w' = {<<x', [{x'} -> Nat]>>}
Inv == x < 2
Vw == x
====
INIT Init
NEXT Next
INVARIANT Inv
VIEW Vw
