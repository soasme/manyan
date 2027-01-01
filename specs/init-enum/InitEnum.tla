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
(* The count as code (the second half of this spec). Under -jit the        *)
(* enumeration is also written as C, init_enum(from), by the unit that     *)
(* holds the actions' code, once the check has it built: the checker      *)
(* counts the first candidates itself, and when the code is loaded, at a   *)
(* candidate h, the code counts the rest, from candidate h + 1 (Tiles:     *)
(* each candidate once, whatever h). The code writes no values: for each   *)
(* candidate it runs the filters and the invariants on the tables' words,  *)
(* and for each state that passes, its fingerprint is the fold of its      *)
(* variables' hashes (each from its table, one hash for each value) in the *)
(* order the variables are declared, as the engine folds them, not the     *)
(* order Init takes them (FpSame), and its record is the tables' own       *)
(* bytes. An error of a check ends the code at once (a jump out of the      *)
(* loops, as the check's own failure is): the checker keeps none and the   *)
(* engine computes Init (Same, as before). The hunts are "restart" (the    *)
(* code counts from the first candidate: the first h twice), "skip" (from  *)
(* h + 2: one never counted) and "fp_enum_order" (the fold in Init's order *)
(* of conjuncts).                                                           *)
(*                                                                          *)
(* Not modelled, pinned by tests instead: a filter between the generators  *)
(* (not planned: the enumeration is only for filters after each generator),*)
(* Init under -workers (not planned), constraints (not planned), sets      *)
(* whose engine order is not sorted (S \cup T and UNION, duplicates kept)  *)
(* and records, whose tables the engine's generator gives all the same.    *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT Order   \* the enumeration: "engine", as built, or "slots_reversed", "vars_reversed", "bits_binary", "no_fallback", "restart", "skip", "fp_enum_order"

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
N == Len(TabX) * Len(TabF) * Len(TabS)   \* the candidates
Handovers == {0, 21, N}   \* the candidates the checker counts before the code is loaded
\* The counter over the tables' indexes, the last variable's fastest (the first's, "vars_reversed").
Packed == [n \in 1 .. (Len(TabX) * Len(TabF) * Len(TabS)) |->
            LET m == n - 1
                lx == Len(TabX)
                lf == Len(TabF)
                ls == Len(TabS)
            IN IF Order = "vars_reversed"
               THEN Cand(TabX[(m % lx) + 1], TabF[((m \div lx) % lf) + 1], TabS[(m \div (lx * lf)) + 1])
               ELSE Cand(TabX[(m \div (lf * ls)) + 1], TabF[((m \div ls) % lf) + 1], TabS[(m % ls) + 1])]

\* P's table and the invariant's, chosen by Init: any of them; and the candidate h where the code takes over.
VARIABLES errs, bads, drop, h
vars == <<errs, bads, drop, h>>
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
Init == errs \in One /\ bads \in One /\ drop \in 1 .. 3 /\ h \in Handovers
Spec == Init /\ [][UNCHANGED vars]_vars

\* The candidates counted, in the order they are: the checker's first h, then the code's from h + 1.
CodeFrom(g) == CASE Order = "restart" -> 1
               [] Order = "skip" -> g + 2
               [] OTHER -> g + 1
Counted(g) == [i \in 1 .. g |-> i] \o [j \in 1 .. (N - CodeFrom(g) + 1) |-> CodeFrom(g) + j - 1]
Tiles == Counted(h) = [i \in 1 .. N |-> i]
CountsOf == LET p == Packed IN [g \in Handovers |-> [j \in DOMAIN Counted(g) |-> p[Counted(g)[j]]]]
Counts == CountsOf[h]

\* A value's hash, one for each variable and value; the fold in the order the variables are declared (s, x, f).
HX(c) == c.x
HF(c) == c.f[1] * 2 + c.f[2] + 1
HS(c) == 1 + Cardinality(c.s) * 8 + (IF 1 \in c.s THEN 1 ELSE 0) + (IF 2 \in c.s THEN 2 ELSE 0) + (IF 3 \in c.s THEN 4 ELSE 0)
Fold(a, b, c) == (((a * 31) + b) * 31 + c) % 1000003
EngineFp(c) == Fold(HS(c), HX(c), HF(c))
CodeFp(c) == IF Order = "fp_enum_order" THEN Fold(HX(c), HF(c), HS(c)) ELSE Fold(HS(c), HX(c), HF(c))
FpSame == LET cs == Counts IN \A i \in DOMAIN cs : CodeFp(cs[i]) = EngineFp(cs[i])

\* What the packed enumeration gives: its states if P and the invariants say of each candidate,
\* else (an error, a violation) none kept and the engine's own run.
Result == LET r == Run(Counts, 1, <<>>)
          IN IF r.stop = <<"none">> THEN r
             ELSE IF Order = "no_fallback" THEN [r EXCEPT !.stop = <<r.stop[1]>>]
             ELSE Run(Engine, 1, <<>>)
\* The initial states and the report are the engine's.
Same == Result = Run(Engine, 1, <<>>)
\* Each candidate counted once, whatever the counter.
ASSUME Covers == Len(Packed) = Cardinality(Cands) /\ Elems(Packed) = Cands
====
