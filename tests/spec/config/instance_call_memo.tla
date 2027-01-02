---- MODULE instance_call_memo ----
\* A call through an instance is kept like the same call written in its own module, by its instance as well as its arguments: two instances of one module, which differ in a constant, give each its own answer, whoever asks first.
EXTENDS Naturals
VARIABLE x
One == INSTANCE Above WITH K <- 1
Two == INSTANCE Above WITH K <- 2
Init == x = 0
Next == x' = (x + 1) % 6
S == {0, 1, 2, 3}
Inv == /\ One!Count(S) = 2
       /\ Two!Count(S) = 1
       /\ One!Sum(S) = 6
       /\ Two!Sum(S) = 6
====
INIT Init
NEXT Next
INVARIANT Inv
