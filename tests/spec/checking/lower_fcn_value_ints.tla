---- MODULE lower_fcn_value_ints ----
\* A function of functions of integers, whose EXCEPT clause sets a row to a
\* function constructor (a vote counted again for every server but the one
\* that casts it): each slot an integer written as its rank, the one it is
\* given or the one it has.
\* lowered: none given up
EXTENDS Naturals
VARIABLE votes
Servers == 1 .. 3
Bump(s) == [t \in Servers |-> IF t = s THEN votes[s][t] ELSE (votes[s][t] + 1) % 3]
Init == votes = [s \in Servers |-> [t \in Servers |-> 0]]
Next == \E s \in Servers : votes' = [votes EXCEPT ![s] = Bump(s)]
TypeOK == votes \in [Servers -> [Servers -> 0 .. 2]]
====

INIT Init
NEXT Next
INVARIANT TypeOK
