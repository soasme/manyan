---- MODULE fingerprint_init_lazy_compare_simulate ----
\* options: -simulate num=1 -depth 3
\* As fingerprint_init_lazy_compare. Simulating, TLC normalizes the initial states, and the error comparing them
\* is its EvalException.
\* (tlc-001) An initial state holds a set of two lazy functions, one
\* failing: TLC fails comparing them as it fingerprints the state, in
\* Init's frame, and prints its call stack replaying Init.
EXTENDS Integers
VARIABLE x
Init == x = {[e \in SUBSET {1} |-> 1 \div 0],
             [e \in SUBSET {1} |-> 1]}
Next == UNCHANGED x
====
INIT Init
NEXT Next
