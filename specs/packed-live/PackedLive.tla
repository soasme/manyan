---- MODULE PackedLive ----
(***************************************************************************)
(* -jit's packed search where the model has temporal properties (PROPERTY  *)
(* with fairness, and under SYMMETRY too), which today leave it to the     *)
(* engine. The engine checks them on a behaviour graph it records as it     *)
(* searches: for each state it expands, in order, each action's successors *)
(* in order, an edge add_edge(state, successor, action) to each one, new   *)
(* or found before, its successor the least of its permutations under      *)
(* SYMMETRY; then note_expanded(state), and at some expansions (its cuts,  *)
(* live_cut_in) a check of the graph so far, whose first failure is the    *)
(* verdict: the property's name and its lasso. The check, and the values   *)
(* its atoms read, are the engine's own (pem_holds over decoded states).   *)
(*                                                                          *)
(* The packed search makes the same calls in the same order: it records    *)
(* the graph, and leaves the checks to the engine. A packed state's values *)
(* are the engine's (specs/layout-infer), so the atoms read the same.      *)
(*                                                                          *)
(* Guarantees: the calls the checks see are the engine's, the same edges,  *)
(* actions and order, the same states noted, and the same cuts (Same):     *)
(* so the verdict, the property named and the trace are TLC's, as the      *)
(* engine's are. Under SYMMETRY TLC's caveat stands (a liveness check on   *)
(* the quotient may miss a violation); the packed search keeps the same    *)
(* quotient. Record picks what the packed search records: "all", the       *)
(* design; the hunts "new" (edges to new states only: a state found again  *)
(* loses the edge that closes a cycle), "unlabelled" (no action: fairness  *)
(* of one action sees any step) and "raw" (an edge to the successor as     *)
(* made, not its least permutation: two nodes for one class).              *)
(*                                                                          *)
(* Not modelled: the action properties ([][A]_v), checked on each step's   *)
(* values as now; -workers (sequential search only, as the packed search). *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS N,       \* the states are 0 .. N - 1, 0 the initial one
          Sym,     \* TRUE: SYMMETRY swaps states 1 and 2
          Cut,     \* the engine checks the graph after each Cut expansions
          Record   \* "all", the design, or "new", "unlabelled", "raw"

States == 0 .. N - 1
Acts == <<"a", "b">>
Perm == [s \in States |-> IF Sym /\ s = 1 THEN 2 ELSE IF Sym /\ s = 2 THEN 1 ELSE s]
Canon(t) == IF Perm[t] < t THEN Perm[t] ELSE t
Ord(S) == CHOOSE q \in [1 .. Cardinality(S) -> S] : \A i, j \in DOMAIN q : i < j => q[i] < q[j]
Set(sq) == {sq[i] : i \in DOMAIN sq}

\* The calls one search makes, as a sequence: <<"edge", s, a, t>>,
\* <<"expanded", s>>, <<"cut">>. succ[s][a] is a's successors of s.
RECURSIVE Search(_, _, _, _, _, _)
Search(succ, queue, seen, calls, n, packed) ==
  IF queue = <<>> THEN calls
  ELSE LET s == Head(queue)
           steps == [i \in 1 .. Len(Acts) |-> Ord(succ[s][Acts[i]])]
           RECURSIVE Emit(_, _, _, _, _)
           Emit(i, j, q, sn, cs) ==
             IF i > Len(Acts) THEN [q |-> q, seen |-> sn, calls |-> cs]
             ELSE IF j > Len(steps[i]) THEN Emit(i + 1, 1, q, sn, cs)
             ELSE LET raw == steps[i][j]
                      t == Canon(raw)
                      new == t \notin sn
                      e == <<"edge", s, IF packed /\ Record = "unlabelled" THEN "none" ELSE Acts[i],
                             IF packed /\ Record = "raw" THEN raw ELSE t>>
                      keep == ~packed \/ Record # "new" \/ new
                  IN Emit(i, j + 1, IF new THEN Append(q, t) ELSE q, sn \cup {t}, IF keep THEN Append(cs, e) ELSE cs)
           r == Emit(1, 1, Tail(queue), seen, calls)
           cs == Append(r.calls, <<"expanded", s>>)
       IN Search(succ, r.q, r.seen, IF (n + 1) % Cut = 0 THEN Append(cs, <<"cut">>) ELSE cs, n + 1, packed)

Calls(succ, packed) == Search(succ, <<Canon(0)>>, {Canon(0)}, <<>>, 0, packed)

\* A model: each state's successors by each action, at most one.
VARIABLE succ
Init == succ \in [States -> [Set(Acts) -> {{}} \cup {{t} : t \in States}]]
Spec == Init /\ [][FALSE]_succ

Same == Calls(succ, TRUE) = Calls(succ, FALSE)
====
