---- MODULE InitEnum ----
(***************************************************************************)
(* -comp's initial states counted through the packed words (init-enum),   *)
(* not yet built. Init is a conjunction: x \in X, f \in [D -> S] and       *)
(* s \in SUBSET B, each set exactly its variable's universe, then a filter *)
(* P. The engine (gen, K_AND) takes the conjuncts left to right, one loop  *)
(* within the other: the first conjunct's loop is outermost. It takes X    *)
(* sorted; [D -> S] with the last domain element's value fastest           *)
(* (each_function); SUBSET B smaller subsets first, then those of a size   *)
(* in the order of their elements (each_subset), not as binary numbers.    *)
(* Once every variable has a value it evaluates P (gen_cont), and checks   *)
(* each state it emits at once (init_emit): it stops at the first error    *)
(* of P, or at the first state that violates an invariant.                 *)
(* The packed enumeration is a counter of wheels, innermost last: x's      *)
(* rank, f's slots in domain order, s's bits stepped as each_subset steps  *)
(* its combinations. Each count is unpacked, filtered by P, and checked.   *)
(* Here P is a table: one candidate may be its error (errs), one state may *)
(* violate the invariant (bads), and drop picks the states P is FALSE for. *)
(*                                                                          *)
(* Guarantees: for any P, the packed enumeration emits the engine's        *)
(* states in the engine's order and stops where the engine stops, at the   *)
(* same error or violation (Same), so a report, its trace and the order of *)
(* the search after are the engine's; each candidate is counted once       *)
(* (Covers). Order picks the counter: "engine", as built. The hunts are    *)
(* wrong counters, each of which Same sees: "slots_reversed" (the first    *)
(* slot fastest), "vars_reversed" (the last variable outermost) and        *)
(* "bits_binary" (s's bits counted as a binary number).                    *)
(*                                                                          *)
(* Not modelled, pinned by tests instead: a filter between the generators  *)
(* (the engine evaluates a conjunct where it stands, once its variables    *)
(* are bound; the counter must evaluate it at the same digit and, FALSE,   *)
(* skip the digits below, or an impure one runs more often), Init under    *)
(* -workers (sliced by the engine's choices), sets whose engine order is   *)
(* not sorted (S \cup T and UNION, duplicates kept) and records (fields in *)
(* the record set's order, the last fastest). The same enumeration could   *)
(* later serve the default mode; it is kept under -comp for now.           *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT Order   \* the counter: "engine", as built, or "slots_reversed", "vars_reversed", "bits_binary"

\* The universes, sorted: a rank is a place in them, less one.
X == <<1, 2>>        \* x's
S == <<0, 1>>        \* each slot's of f
D == <<1, 2>>        \* f's domain, in slot order
B == <<1, 2, 3>>     \* s's: bit i for B[i]

RECURSIVE Flat(_)
Flat(ss) == IF ss = <<>> THEN <<>> ELSE Head(ss) \o Flat(Tail(ss))
Map(sq, F(_)) == [i \in 1 .. Len(sq) |-> F(sq[i])]
Elems(sq) == {sq[i] : i \in DOMAIN sq}

\* The engine's orders. [D -> S]: one loop for each domain element, the first outermost.
FcnOrder == Flat(Map(S, LAMBDA a : Map(S, LAMBDA b : <<a, b>>)))
\* SUBSET B: by size, then lexicographically by the places of their elements.
Places(T) == LET n == Cardinality(T)
             IN [i \in 1 .. n |-> CHOOSE j \in T : Cardinality({k \in T : k < j}) = i - 1]
Lex(p, q) == \E i \in DOMAIN p : p[i] < q[i] /\ \A j \in 1 .. i - 1 : p[j] = q[j]
Before(T, U) == Cardinality(T) < Cardinality(U)
                \/ (Cardinality(T) = Cardinality(U) /\ Lex(Places(T), Places(U)))
PlaceSets == SUBSET (1 .. Len(B))
SubsetOrder == [i \in 1 .. Cardinality(PlaceSets) |->
                  {B[j] : j \in CHOOSE T \in PlaceSets : Cardinality({U \in PlaceSets : Before(U, T)}) = i - 1}]
Cand(x, f, s) == [x |-> x, f |-> f, s |-> s]
Engine == Flat(Map(X, LAMBDA x : Flat(Map(FcnOrder, LAMBDA f :
            Map(SubsetOrder, LAMBDA s : Cand(x, f, s))))))
Cands == Elems(Engine)

\* The packed words: x's rank, f's slots, s's bits.
Unpack(w) == Cand(X[w.r + 1], [j \in 1 .. Len(D) |-> S[w.sl[j] + 1]], {B[i] : i \in {i \in 1 .. Len(B) : w.bits[i] = 1}})
First == [r |-> 0, sl |-> <<0, 0>>, bits |-> <<0, 0, 0>>]

\* A wheel: "x", "f1", "f2" or "s". Turn gives the words with it one on, or none: a carry.
BitsOf(places) == [i \in 1 .. Len(B) |-> IF i \in places THEN 1 ELSE 0]
\* each_subset's next_combination, on the places of the bits: the next of
\* the same size, else the first of the next size; none after B.
NextComb(bits) ==
  LET c == Places({i \in 1 .. Len(B) : bits[i] = 1})
      k == Len(c)
      n == Len(B)
      can == {i \in 1 .. k : c[i] < n - k + i}
  IN IF can # {} THEN
       LET i == CHOOSE i \in can : \A j \in can : j <= i
       IN {BitsOf({c[j] : j \in 1 .. i - 1} \cup {c[i] + 1 + (j - i) : j \in i .. k})}
     ELSE IF k < n THEN {BitsOf(1 .. k + 1)} ELSE {}
\* A binary increment, bit 1 the lowest.
RECURSIVE Inc(_, _)
Inc(bits, i) == IF i > Len(B) THEN {}
                ELSE IF bits[i] = 0 THEN {[bits EXCEPT ![i] = 1]}
                ELSE Inc([bits EXCEPT ![i] = 0], i + 1)
Turn(wh, w) ==
  CASE wh = "x" -> IF w.r + 1 < Len(X) THEN {[w EXCEPT !.r = @ + 1]} ELSE {}
    [] wh = "f1" -> IF w.sl[1] + 1 < Len(S) THEN {[w EXCEPT !.sl[1] = @ + 1]} ELSE {}
    [] wh = "f2" -> IF w.sl[2] + 1 < Len(S) THEN {[w EXCEPT !.sl[2] = @ + 1]} ELSE {}
    [] wh = "s" -> {[w EXCEPT !.bits = b] : b \in IF Order = "bits_binary" THEN Inc(w.bits, 1) ELSE NextComb(w.bits)}
Reset(wh, w) ==
  CASE wh = "x" -> [w EXCEPT !.r = 0]
    [] wh = "f1" -> [w EXCEPT !.sl[1] = 0]
    [] wh = "f2" -> [w EXCEPT !.sl[2] = 0]
    [] wh = "s" -> [w EXCEPT !.bits = First.bits]
Wheels == CASE Order \in {"engine", "bits_binary"} -> <<"x", "f1", "f2", "s">>
            [] Order = "slots_reversed" -> <<"x", "f2", "f1", "s">>
            [] Order = "vars_reversed" -> <<"s", "f1", "f2", "x">>
\* The next count: the innermost wheel that can turn turns, those inside it back to
\* their first; none after the last.
RECURSIVE StepAt(_, _)
StepAt(w, i) == IF i = 0 THEN {}
                ELSE LET t == Turn(Wheels[i], w)
                     IN IF t = {} THEN StepAt(Reset(Wheels[i], w), i - 1) ELSE t
RECURSIVE Count(_)
Count(w) == LET n == StepAt(w, Len(Wheels)) IN IF n = {} THEN <<w>> ELSE <<w>> \o Count(CHOOSE v \in n : TRUE)
Packed == Map(Count(First), Unpack)

\* P's table and the invariant's, chosen by Init: any of them.
VARIABLES errs, bads, drop
vars == <<errs, bads, drop>>
Dropped(c) == CASE drop = 1 -> FALSE
              [] drop = 2 -> c.f[1] = c.f[2]
              [] drop = 3 -> c.s = {}

\* A check of the candidates in order: P's error stops it, FALSE skips, a bad state stops it once emitted.
RECURSIVE Run(_, _, _)
Run(sq, i, out) ==
  IF i > Len(sq) THEN [states |-> out, stop |-> <<"none">>]
  ELSE LET c == sq[i]
       IN IF c \in errs THEN [states |-> out, stop |-> <<"error", c>>]
          ELSE IF Dropped(c) THEN Run(sq, i + 1, out)
          ELSE IF c \in bads THEN [states |-> Append(out, c), stop |-> <<"violation", c>>]
          ELSE Run(sq, i + 1, Append(out, c))

One == {{}} \cup {{c} : c \in Cands}
Init == errs \in One /\ bads \in One /\ drop \in 1 .. 3
Spec == Init /\ [][UNCHANGED vars]_vars

\* The packed enumeration's states, order and stop are the engine's.
Same == Run(Packed, 1, <<>>) = Run(Engine, 1, <<>>)
\* Each candidate counted once, whatever the counter.
ASSUME Covers == Len(Packed) = Cardinality(Cands) /\ Elems(Packed) = Cands
====
