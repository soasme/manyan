---- MODULE prime_selected_fcn ----
\* Primed lazy functions and filters (including those kept lazy by
\* function application on a tuple or record) evaluate in the next state
\* (manyan-018).
\* options: -deadlock
EXTENDS Integers, TLC
VARIABLES x, y
F == [t \in Nat |-> x]
G == <<[t \in {1} |-> x]>>[1]
H == [f |-> [t \in {1} |-> x]]["f"]
S == {t \in Nat : t = x}
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = G'[1] /\ x' \in S' /\ F'[1] = x'
        /\ (<<[t \in {1} |-> TLCGet("level")]>>[1])'[1] = x' + 1
Spec == Init /\ [][Next]_<<x, y>>
Inv == y = x
P1 == [][G' # G]_x
P2 == [][H' # H]_x
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY P1
PROPERTY P2
