---- MODULE InitEnum ----
(***************************************************************************)
(* -jit's initial states counted through the packed words, each candidate  *)
(* never built as values. Init is a conjunction: x \in X, f \in [D -> S]   *)
(* and s \in SUBSET B, each set a constant and exactly its variable's      *)
(* layout's universe (specs/layout-infer: the layout comes from Init's own *)
(* conjuncts, not from a sample of states), then a filter P. The engine    *)
(* (gen, K_AND) takes the conjuncts left to right, one loop within the     *)
(* other: the first conjunct's loop is outermost. Once every variable has  *)
(* a value it evaluates P (gen_cont), and checks each state it emits at    *)
(* once (init_emit): it stops at the first error of P, or at the first     *)
(* state that violates an invariant.                                       *)
(* The packed enumeration lists each variable's values once, in the order  *)
(* the engine's own generator gives its conjunct alone (a table of packed  *)
(* words), then counts through the tables as the engine's loops do: the    *)
(* first variable's index outermost. Each count is filtered by P's code on *)
(* its words and checked by the invariants' code. It reports nothing: at   *)
(* the first candidate whose P is an error or unknown, or whose state      *)
(* violates an invariant, it keeps none of the states it passed and the    *)
(* engine computes the initial states from the start, and reports what it  *)
(* finds. Here P is a table: one candidate may be its error (errs), one    *)
(* state may violate the invariant (bads), and drop picks the states P is  *)
(* FALSE for.                                                              *)
(*                                                                          *)
(* Guarantees: for any P, the initial states and what is reported are the  *)
(* engine's (Same): the states in its order, or its error or violation,    *)
(* with its trace; each candidate is counted once (Covers). Order picks    *)
(* the enumeration: "engine", as built. The hunts are wrong ones, each of  *)
(* which Same sees: "slots_reversed" (a function's table with the first    *)
(* slot fastest), "vars_reversed" (the last variable outermost),           *)
(* "bits_binary" (a subset's table counted as binary numbers) and          *)
(* "no_fallback" (a stop reported by the packed enumeration, which cannot  *)
(* say the error or the state as the engine does).                         *)
(*                                                                          *)
(* Not modelled, pinned by tests instead: a filter between the generators  *)
(* (not planned: the enumeration is only for filters after each generator),*)
(* Init under -workers (not planned), constraints (not planned), sets      *)
(* whose engine order is not sorted (S \cup T and UNION, duplicates kept)  *)
(* and records, whose tables the engine's generator gives all the same.    *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT Order   \* the enumeration: "engine", as built, or "slots_reversed", "vars_reversed", "bits_binary", "no_fallback"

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


\* The tables: each variable's values alone, as the engine's generator gives them.
BinOrder == [i \in 1 .. 2 ^ Len(B) |-> {B[j] : j \in {j \in 1 .. Len(B) : (((i - 1) \div 2 ^ (j - 1)) % 2) = 1}}]
TabX == X
TabF == IF Order = "slots_reversed" THEN Flat(Map(S, LAMBDA b : Map(S, LAMBDA a : <<a, b>>))) ELSE FcnOrder
TabS == IF Order = "bits_binary" THEN BinOrder ELSE SubsetOrder
\* The counter over the tables' indexes, the last variable's fastest (the first's, "vars_reversed").
Packed == [n \in 1 .. (Len(TabX) * Len(TabF) * Len(TabS)) |->
            LET m == n - 1
                lx == Len(TabX)
                lf == Len(TabF)
                ls == Len(TabS)
            IN IF Order = "vars_reversed"
               THEN Cand(TabX[(m % lx) + 1], TabF[((m \div lx) % lf) + 1], TabS[(m \div (lx * lf)) + 1])
               ELSE Cand(TabX[(m \div (lf * ls)) + 1], TabF[((m \div ls) % lf) + 1], TabS[(m % ls) + 1])]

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

\* What the packed enumeration gives: its states if P and the invariants say of each candidate,
\* else (an error, a violation) none kept and the engine's own run.
Result == LET r == Run(Packed, 1, <<>>)
          IN IF r.stop = <<"none">> THEN r
             ELSE IF Order = "no_fallback" THEN [r EXCEPT !.stop = <<r.stop[1]>>]
             ELSE Run(Engine, 1, <<>>)
\* The initial states and the report are the engine's.
Same == Result = Run(Engine, 1, <<>>)
\* Each candidate counted once, whatever the counter.
ASSUME Covers == Len(Packed) = Cardinality(Cands) /\ Elems(Packed) = Cands
====
