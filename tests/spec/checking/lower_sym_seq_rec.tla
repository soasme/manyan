---- MODULE lower_sym_seq_rec ----
\* Sequences of records under SYMMETRY, as Percolator's key_write. Of Init's
\* states only one has a record, so that the layout has one, and the others
\* step before any step appends one: -jit fingerprints them under every
\* permutation with layouts whose record has no fields' order yet. Once a
\* record is packed they are made again; s, of few bits, keeps its hashes by
\* its bits, which the new layouts do not share with the old ones.
\* lowered: none given up
EXTENDS Naturals, Sequences, TLC
CONSTANT Keys
VARIABLES w, n, s
Init == n \in 0 .. 2 /\ s = [k \in Keys |-> IF n = 2 THEN Keys ELSE {}] /\ w = [k \in Keys |-> IF n = 1 THEN <<[ts |-> 1, start |-> 1]>> ELSE <<>>]
Next == \/ n = 1 /\ \E k \in Keys : Len(w[k]) < 2 /\ w' = [w EXCEPT ![k] = Append(@, [ts |-> 1, start |-> 1])] /\ UNCHANGED <<n, s>>
        \/ n = 1 /\ \E k, j \in Keys : j \notin s[k] /\ s' = [s EXCEPT ![k] = @ \cup {j}] /\ UNCHANGED <<w, n>>
        \/ UNCHANGED <<w, n, s>>
Symmetry == Permutations(Keys)
====

INIT Init
NEXT Next
CONSTANT Keys = {a, b}
SYMMETRY Symmetry
