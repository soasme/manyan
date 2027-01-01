---- MODULE LayoutInfer ----
(***************************************************************************)
(* -comp's layout of a variable whose set is inferred, not read from an    *)
(* invariant's conjunct x \in S: from a disjunction x \in S \/ x = v (S    *)
(* and v), or from what Init and the actions give it. Such a set may miss  *)
(* values the model reaches, and that is no error: a state whose value is  *)
(* outside it does not pack, and is stored and expanded by the engine, as  *)
(* any value outside a layout's set is. A packed value is its rank in U.   *)
(* U may be larger than the set it is taken from: for a filter            *)
(* {y \in S : P(y)}, U is S, laid out by S's shape, P never evaluated;    *)
(* a value of S that P rejects packs, and the invariant, which the engine  *)
(* checks on values, rejects it as it would: its conjunct x \in S is then  *)
(* never taken as true of a packed state, as an exact layout's is.         *)
(* A state's fingerprint is the engine's, packed or not: a packed one's    *)
(* sums its slots' hashes of the values its ranks stand for (ly_fp, eh),   *)
(* never of the ranks.                                                     *)
(*                                                                          *)
(* Guarantees, for any U, holding the reachable values or not: what is     *)
(* loaded is what was stored; the search keeps one fingerprint for each    *)
(* state it finds, and no two states share one, so it counts the states    *)
(* the engine does.                                                        *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Vals,     \* x's values the model may reach
          U,        \* x's inferred set: a value's rank is its place in U, sorted
          Outside,  \* what packs a value outside U: "engine", as built, or "nearest"
          FpBy      \* what a packed value's fingerprint hashes: "value", as built, or "rank"

Rank(v) == Cardinality({u \in U : u < v}) + 1
Of(r) == CHOOSE v \in U : Rank(v) = r
InU(v) == v \in U
Packs(v) == InU(v) \/ Outside = "nearest"
PackOf(v) == IF InU(v) THEN Rank(v) ELSE 1   \* "nearest": the first rank

\* A state <<x, y>>: y always packs. Stored as x's rank, or whole as the engine's.
Store(s) == IF Packs(s[1]) THEN [packed |-> TRUE, r |-> PackOf(s[1]), y |-> s[2], v |-> s]
            ELSE [packed |-> FALSE, r |-> 0, y |-> s[2], v |-> s]
Load(x) == IF x.packed THEN <<Of(x.r), x.y>> ELSE x.v
\* The engine's fingerprint of a state, and the packed search's of its words.
Fp(s) == <<"v", s[1], s[2]>>
FpOf(x) == IF ~x.packed THEN Fp(x.v)
           ELSE IF FpBy = "value" THEN Fp(<<Of(x.r), x.y>>) ELSE <<"v", x.r, x.y>>

\* A step: x and y move by one, around Vals.
N == Cardinality(Vals)
Succ(s) == {<<(s[1] + 1) % N, s[2]>>, <<s[1], (s[2] + 1) % 2>>}

VARIABLES val, st, seen, fps, gen   \* gen: each state the search generated
vars == <<val, st, seen, fps, gen>>

Init == /\ val = <<0, 0>>
        /\ st = Store(<<0, 0>>)
        /\ seen = {<<0, 0>>}
        /\ fps = {FpOf(Store(<<0, 0>>))}
        /\ gen = {<<0, 0>>}

\* The search expands a state it found; a successor whose fingerprint it has is not new.
Step == \E s \in seen : \E t \in Succ(s) :
          /\ val' = t
          /\ st' = Store(t)
          /\ fps' = fps \cup {FpOf(st')}
          /\ seen' = IF FpOf(st') \in fps THEN seen ELSE seen \cup {t}
          /\ gen' = gen \cup {t}

Spec == Init /\ [][Step]_vars

\* What is loaded is what was stored.
Kept == Load(st) = val
\* Each state generated is kept, by a fingerprint of its own: the engine's count.
Counted == gen \subseteq seen /\ Cardinality(fps) = Cardinality(seen)
TypeOK == seen \subseteq Vals \X {0, 1}
====
