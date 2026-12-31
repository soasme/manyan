---- MODULE JitSeen ----
(***************************************************************************)
(* -jit's seen table with full fingerprints in its slots (#1645).          *)
(* A slot holds its state's whole 64-bit fingerprint and its index, not    *)
(* 2 bits of the fingerprint and an index whose record is read to compare  *)
(* the rest: a lookup reads the slots (and, with -metadir, the runs) and   *)
(* nothing else. Open addressing, linear probing; the table doubles when   *)
(* it is half full, rehashing from the fingerprints in its slots; with     *)
(* -metadir a full table is spilled into a run and emptied.                *)
(*                                                                         *)
(* The set of states is the set of fingerprints, as TLC's: two states of   *)
(* one fingerprint are one state, the first found, and the second is seen. *)
(* Fp[s] is the fingerprint of state s, which several states may share.    *)
(*                                                                         *)
(* Guarantees: a lookup answers as the set of fingerprints inserted does,  *)
(* with the index of the first state of that fingerprint (Agrees); the     *)
(* states kept are the distinct fingerprints (Counted); no state is lost   *)
(* by a resize or a spill (Kept); each slot is its record's fingerprint,   *)
(* so no record need be read (Slots).                                      *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Fp,          \* the fingerprint of each state, a sequence
          Size0,       \* the table's first size, a power of 2
          MaxSpills,   \* how often a table may spill into a run
          TagOnly,     \* a hunt: a match on the fingerprint's top bit alone
          KeepRuns     \* FALSE, a hunt: a spill forgets its states

Collide == <<0, 0, 1, 5, 4>>   \* states 1 and 2 collide; 1, 3 and 4 share a home slot of 4

States == 1..Len(Fp)
Empty == [fp |-> 0 - 1, idx |-> 0]
IsEntry(e) == e # Empty

VARIABLES table, runs, order, spills
vars == <<table, runs, order, spills>>
\* table: the slots, 1..size; runs: the entries spilled; order: the states kept, by index

Size == Len(table)
Entries(t) == SelectSeq(t, IsEntry)

\* Put the entries in order into a table of n empty slots, each at the first empty one from its home.
RECURSIVE Put(_, _)
Put(t, es) ==
    IF es = <<>> THEN t
    ELSE LET n == Len(t)
             h == Head(es).fp % n
             d == CHOOSE d \in 0..(n - 1): t[((h + d) % n) + 1] = Empty /\ \A e \in 0..(d - 1): t[((h + e) % n) + 1] # Empty
         IN Put([t EXCEPT ![((h + d) % n) + 1] = Head(es)], Tail(es))

Match(e, s) == IF TagOnly THEN e.fp \div 4 = Fp[s] \div 4 ELSE e.fp = Fp[s]

\* The indexes a lookup of s finds: the probe's slots up to the first empty one, then the runs.
Hits(s) ==
    LET n == Size
        h == Fp[s] % n
    IN {table[((h + d) % n) + 1].idx : d \in {d \in 0..(n - 1) :
           /\ \A e \in 0..d: table[((h + e) % n) + 1] # Empty
           /\ Match(table[((h + d) % n) + 1], s)}}
       \cup {e.idx : e \in {e \in runs : Match(e, s)}}

Init == /\ table = [i \in 1..Size0 |-> Empty]
        /\ runs = {}
        /\ order = <<>>
        /\ spills = 0

\* The search reaches s: seen when a lookup finds it, else it is kept, the table doubling first if it is half full.
Visit(s) ==
    /\ Hits(s) = {}
    /\ LET es == Entries(table)
           bigger == (Len(es) + 1) * 2 >= Size
           t == IF bigger THEN Put([i \in 1..(2 * Size) |-> Empty], es) ELSE table
       IN table' = Put(t, <<[fp |-> Fp[s], idx |-> Len(order) + 1]>>)
    /\ order' = Append(order, s)
    /\ UNCHANGED <<runs, spills>>

\* A full table's states go to a run, and the table is emptied.
Spill == /\ spills < MaxSpills
         /\ Entries(table) # <<>>
         /\ spills' = spills + 1
         /\ runs' = IF KeepRuns THEN runs \cup {e \in {table[i] : i \in 1..Size} : IsEntry(e)} ELSE runs
         /\ table' = [i \in 1..Size |-> Empty]
         /\ UNCHANGED order

Next == (\E s \in States : Visit(s)) \/ Spill \/ UNCHANGED vars   \* or the search ends
Spec == Init /\ [][Next]_vars

\* The engine's: the first state of each fingerprint.
FirstIdx(s) == CHOOSE i \in 1..Len(order) : Fp[order[i]] = Fp[s]
Seen(s) == \E i \in 1..Len(order) : Fp[order[i]] = Fp[s]

Agrees == \A s \in States : Hits(s) = IF Seen(s) THEN {FirstIdx(s)} ELSE {}
Counted == Len(order) = Cardinality({Fp[order[i]] : i \in 1..Len(order)})
Kept == {e.idx : e \in runs \cup {e \in {table[i] : i \in 1..Size} : IsEntry(e)}} = 1..Len(order)
Slots == \A e \in runs \cup {e \in {table[i] : i \in 1..Size} : IsEntry(e)} : e.fp = Fp[order[e.idx]]
====
