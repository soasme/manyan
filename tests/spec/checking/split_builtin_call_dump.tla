---- MODULE split_builtin_call_dump ----
\* options: -continue -dump dot states
\* As split_builtin_call, with -continue: TLC replays the step to the
\* successor it cannot complete, and -dump has the steps before it again.
\* A call of a built-in operator is one action, named by it and located at
\* the call.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 \/ Assert(x < 2, "big")
Inv == x < 3
====
INIT Init
NEXT Next
INVARIANT Inv
