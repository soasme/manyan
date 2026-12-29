---- MODULE SeqLayout ----
(***************************************************************************)
(* -comp's layout of a sequence, as of x \in Seq(S) with S a finite set    *)
(* (MCLamportMutex's network): a length, then Cap cells, each in S's       *)
(* layout. A sequence that is no longer than Cap is stored as its words;   *)
(* one that is longer does not pack, and is stored in the engine's         *)
(* encoding, as any value outside a layout's set is, and expanded by the   *)
(* engine. The cells past the length keep what a value before left there.  *)
(* A packed value's fingerprint is the sum of what its slots add, as an    *)
(* LY_FCN's is, over its first len slots only.                             *)
(* A sequence that holds an element outside S does not pack either, as a  *)
(* value outside an atom's universe does not: it is the engine's, whatever *)
(* its length. The model's Elems are all in S, so it does not show this;   *)
(* tests/spec pins it (a TypeOK that x \in Seq(S) violates).               *)
(*                                                                          *)
(* Guarantees: what is loaded is what was stored, whatever its length; a   *)
(* value's fingerprint is its own, packed or not, so the search finds as   *)
(* many states as the engine does.                                         *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Elems, Cap, MaxLen,
          FitsUpTo,   \* the longest value that packs: Cap, as built
          FpCells     \* the cells a fingerprint sums: "len", as built, or "all"

Seqs == UNION {[1 .. n -> Elems] : n \in 0 .. MaxLen}
Min(a, b) == IF a < b THEN a ELSE b

\* A value's words over the words before: the cells past its length are left as they were.
Packed(s, old) == [len |-> Len(s), cells |-> [i \in 1 .. Cap |-> IF i <= Len(s) THEN s[i] ELSE old.cells[i]]]
Blank == [len |-> 0, cells |-> [i \in 1 .. Cap |-> CHOOSE e \in Elems : TRUE]]
Unpacked(w) == [i \in 1 .. Min(w.len, Cap) |-> w.cells[i]]

\* The engine's fingerprint of a value, and the packed search's of its words.
Fp(v) == v
FpWords(w) == IF FpCells = "len" THEN Unpacked(w) ELSE <<w.len, w.cells>>

Store(s, old) == IF Len(s) <= FitsUpTo THEN [packed |-> TRUE, w |-> Packed(s, old), v |-> <<>>]
                 ELSE [packed |-> FALSE, w |-> old, v |-> s]
Load(x) == IF x.packed THEN Unpacked(x.w) ELSE x.v
FpOf(x) == IF x.packed THEN FpWords(x.w) ELSE Fp(x.v)

\* A step of the model: Append, Tail, or a value the engine computes whole.
Succ(s) == {Append(s, e) : e \in Elems} \cup (IF s = <<>> THEN {} ELSE {Tail(s)}) \cup {<<e>> : e \in Elems}

VARIABLES val, st, seen, fps
vars == <<val, st, seen, fps>>

Init == /\ val = <<>>
        /\ st = Store(<<>>, Blank)
        /\ seen = {<<>>}
        /\ fps = {FpOf(Store(<<>>, Blank))}

\* The search expands a state it found, and stores each successor over the words of the last.
Step == \E s \in seen : \E t \in Succ(s) :
          /\ Len(t) <= MaxLen
          /\ val' = t
          /\ st' = Store(t, st.w)
          /\ seen' = seen \cup {t}
          /\ fps' = fps \cup {FpOf(st')}

Spec == Init /\ [][Step]_vars

\* What is loaded is what was stored.
Kept == Load(st) = val
\* A fingerprint for each value found and no more: the engine's count of states.
Counted == Cardinality(fps) = Cardinality(seen)
TypeOK == seen \subseteq Seqs
====
