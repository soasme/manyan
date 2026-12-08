---- MODULE fingerprint_init_lazy_div ----
\* (tlc-001) As fingerprint_init_lazy_choose with \div by zero, an
\* EvalException: TLC cannot fingerprint the state, and its stack trace
\* names the set and the failing body.
\* options: -deadlock
EXTENDS Integers
VARIABLE x
Init == x = {[e \in SUBSET {1} |-> 1 \div 0],
             [e \in SUBSET {1} |-> 1]}
Next == UNCHANGED x
====
INIT Init
NEXT Next
