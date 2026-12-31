---- MODULE Fptable ----
(***************************************************************************)
(* -fpstop's set of fingerprints alone, in slots that hold less than the   *)
(* whole fingerprint: fp goes d slots past its home, fp % Slots, in a slot *)
(* holding fp \div Slots, d, and a mark that the slot is taken. The search *)
(* inserts, writing the mark last; a worker looks a fingerprint up at the  *)
(* same time. No entry moves. Faults that the layout avoids are flags that *)
(* hunt them. That a check stops and resumes as before is Fpstop's.        *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Slots,
          Prints,       \* the fingerprints
          Cap,          \* the states held at most, fewer than Slots
          MaxD,         \* the furthest from home a slot can say
          MarkFirst,    \* the mark written before the rest of the slot
          NoDistance    \* a slot without d

Home(fp) == fp % Slots
Quot(fp) == fp \div Slots
Next_(j) == (j + 1) % Slots
Dist(d) == IF NoDistance THEN 0 ELSE d
Empty == [mark |-> FALSE, q |-> 0, d |-> 0]

VARIABLES table,
          in,       \* the fingerprints inserted
          w,        \* the insert under way: the fingerprint, its slot j, the distance d, its step
          r,        \* the lookup under way
          full      \* a fingerprint found no slot within MaxD: the check stops

vars == <<table, in, w, r, full>>

Idle == [on |-> "idle"]

Init == /\ table = [j \in 0..Slots - 1 |-> Empty]
        /\ in = {} /\ w = Idle /\ r = Idle /\ full = FALSE

Held(j, fp, d) == table[j].q = Quot(fp) /\ table[j].d = Dist(d)

\* The search: probe from home to the fingerprint itself, or to an empty slot.
Begin == /\ w = Idle /\ ~full /\ Cardinality(in) < Cap
         /\ \E fp \in Prints : w' = [on |-> "probe", fp |-> fp, j |-> Home(fp), d |-> 0]
         /\ UNCHANGED <<table, in, r, full>>

Probe == /\ w.on = "probe"
         /\ IF ~table[w.j].mark
            THEN w' = [w EXCEPT !.on = "first"] /\ UNCHANGED <<in, full>>
            ELSE IF Held(w.j, w.fp, w.d)
            THEN w' = Idle /\ in' = in \cup {w.fp} /\ UNCHANGED full   \* there already
            ELSE IF w.d = MaxD
            THEN w' = Idle /\ full' = TRUE /\ UNCHANGED in
            ELSE w' = [w EXCEPT !.j = Next_(@), !.d = @ + 1] /\ UNCHANGED <<in, full>>
         /\ UNCHANGED <<table, r>>

First == /\ w.on = "first"
         /\ table' = IF MarkFirst THEN [table EXCEPT ![w.j].mark = TRUE]
                     ELSE [table EXCEPT ![w.j].q = Quot(w.fp), ![w.j].d = Dist(w.d)]
         /\ w' = [w EXCEPT !.on = "second"]
         /\ UNCHANGED <<in, r, full>>

Second == /\ w.on = "second"
          /\ table' = IF MarkFirst THEN [table EXCEPT ![w.j].q = Quot(w.fp), ![w.j].d = Dist(w.d)]
                      ELSE [table EXCEPT ![w.j].mark = TRUE]
          /\ in' = in \cup {w.fp}
          /\ w' = Idle
          /\ UNCHANGED <<r, full>>

\* A worker: the mark, then the rest. was: in the set when the lookup began.
Look == /\ r = Idle
        /\ \E fp \in Prints : r' = [on |-> "mark", fp |-> fp, j |-> Home(fp), d |-> 0, was |-> fp \in in]
        /\ UNCHANGED <<table, in, w, full>>

Mark == /\ r.on = "mark"
        /\ r' = IF table[r.j].mark THEN [r EXCEPT !.on = "rest"]
                ELSE [on |-> "answer", fp |-> r.fp, was |-> r.was, found |-> FALSE]
        /\ UNCHANGED <<table, in, w, full>>

Rest == /\ r.on = "rest"
        /\ r' = IF Held(r.j, r.fp, r.d) THEN [on |-> "answer", fp |-> r.fp, was |-> r.was, found |-> TRUE]
                ELSE IF r.d = MaxD THEN [on |-> "answer", fp |-> r.fp, was |-> r.was, found |-> FALSE]
                ELSE [r EXCEPT !.on = "mark", !.j = Next_(@), !.d = @ + 1]
        /\ UNCHANGED <<table, in, w, full>>

Answered == r.on = "answer" /\ r' = Idle /\ UNCHANGED <<table, in, w, full>>

Next == Begin \/ Probe \/ First \/ Second \/ Look \/ Mark \/ Rest \/ Answered

Spec == Init /\ [][Next]_vars

(* Guarantees *)

\* The table's marked slots, read back: what least_fp_distance takes.
Home_(j) == (j + Slots - (table[j].d % Slots)) % Slots
Read(j) == (table[j].q * Slots) + Home_(j)
Marked == {j \in 0..Slots - 1 : table[j].mark}

\* No fingerprint lost or held twice, and each read back exactly.
Exact == w.on # "second" => /\ {Read(j) : j \in Marked} = in
                            /\ Cardinality(Marked) = Cardinality(in)

\* A lookup finds what was in the set when it began, and nothing that was never put there.
Lookup == r.on = "answer" =>
            /\ r.was => r.found
            /\ r.found => (r.fp \in in \/ (w.on # "idle" /\ w.fp = r.fp))

\* No entry moves or changes once marked.
Stays == [][\A j \in Marked : table'[j].mark /\ (MarkFirst \/ table'[j] = table[j])]_vars

====
