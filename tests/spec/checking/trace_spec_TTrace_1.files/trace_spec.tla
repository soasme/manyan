---- MODULE trace_spec ----
\* At an error TLC writes a trace exploration spec that replays the
\* behavior it printed, its configuration in the same file: each state's
\* values as TLC prints them, the constants as the configuration gives
\* them, and the model value the spec does not declare.
\* options: -generateSpecTE
EXTENDS Naturals, Sequences
CONSTANTS N, Names
VARIABLES x, log, seen
Init == x = 0 /\ log = <<>> /\ seen = [n \in Names |-> {}]
Next == x < N /\ \E n \in Names :
          /\ x' = x + 1
          /\ log' = Append(log, [who |-> n, at |-> x, kind |-> "inc"])
          /\ seen' = [seen EXCEPT ![n] = @ \cup {x}]
Inv == x < 2
====
CONSTANTS
    N = 3 \* a comment the trace spec drops
    Names = {a}
INIT Init
NEXT Next
INVARIANT Inv
