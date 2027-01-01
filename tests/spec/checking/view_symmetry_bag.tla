---- MODULE view_symmetry_bag ----
\* With a VIEW and a SYMMETRY, TLC takes the least of a state's permutations,
\* and the keys of a bag of messages, records of servers, sort again under
\* each. A successor adds or takes a message, so its keys differ from its
\* state's by a few, and the least state must still be the same one, also
\* where the keys of the state before were records of no server, which a
\* permutation leaves as they are.
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Procs
VARIABLES bag, term
vars == <<bag, term>>
Init == bag = [m \in {} |-> 0] /\ term = [p \in Procs |-> 0]
Send(p, q) == LET m == [from |-> p, to |-> q, term |-> term[p]]
              IN /\ Cardinality(DOMAIN bag) < 4
                 /\ m \notin DOMAIN bag
                 /\ bag' = bag @@ (m :> 1)
                 /\ UNCHANGED term
Tick(t) == LET m == [kind |-> "tick", term |-> t]
           IN /\ m \notin DOMAIN bag
              /\ bag' = bag @@ (m :> 1)
              /\ UNCHANGED term
Receive(m) == /\ bag[m] > 0
              /\ bag' = [bag EXCEPT ![m] = @ - 1]
              /\ UNCHANGED term
Bump(p) == /\ term[p] < 1
           /\ term' = [term EXCEPT ![p] = @ + 1]
           /\ UNCHANGED bag
Next == \/ \E p \in Procs : Bump(p) \/ \E q \in Procs \ {p} : Send(p, q)
        \/ \E m \in DOMAIN bag : Receive(m)
        \/ \E t \in 0..1 : Tick(t)
Sym == Permutations(Procs)
====
CONSTANTS Procs = {p1, p2, p3}
INIT Init
NEXT Next
VIEW vars
SYMMETRY Sym
CHECK_DEADLOCK FALSE
