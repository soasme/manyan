---- MODULE instance_call_memo_set ----
\* A set of 800 counted through two instances of one module, in 4000 states: its calls come back, as do the arguments.
EXTENDS Naturals
VARIABLE x
One == INSTANCE Above WITH K <- 1
Two == INSTANCE Above WITH K <- 2
Init == x = 0
Next == x' = (x + 1) % 4000
S == (0..800) \ {x % 40}
Inv == /\ One!Count(S) >= 790
       /\ Two!Count(S) >= 790
====
INIT Init
NEXT Next
INVARIANT Inv
