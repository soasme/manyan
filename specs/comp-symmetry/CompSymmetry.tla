---- MODULE CompSymmetry ----
(***************************************************************************)
(* -comp under SYMMETRY: the packed search permutes a state's words, not   *)
(* its values. Procs is the symmetry set. A permutation p moves an atom's  *)
(* rank r of a model value m to the rank of p[m] in the same universe; a   *)
(* rank of any other value stays. It moves a function's slot j, over a     *)
(* domain of model values, to the slot of p[dom[j]], and permutes the rank *)
(* the slot holds. It moves a SUBSET's bit i to the bit of p[U[i]]. Of the *)
(* images, the canonical one has the smallest fingerprint, and that is the *)
(* fingerprint the search stores. The fingerprint of words is the engine's *)
(* of the value they stand for (LayoutInfer), so the smallest over the     *)
(* images is the engine's under TLC's symmetry: the smallest over p of the *)
(* fingerprint of the state permuted by p. Here a fingerprint is an        *)
(* injective number (Enc), so "smallest" is <, with no collisions.         *)
(* This rests on two facts. A universe holds all of Procs or none of it:   *)
(* else p[m] has no rank, and the image does not pack. Permuting the words *)
(* commutes with packing: Unpack(Image(p, w)) = Perm(p, Unpack(w)).        *)
(*                                                                          *)
(* Guarantees: the packed search stores the engine's fingerprints, one for *)
(* each orbit it reaches, so it counts the states the engine does          *)
(* (Counted); each canonical image unpacks to a permutation of its state   *)
(* (Orbit).                                                                *)
(* Image picks how the words are permuted: "words", as built. The hunts    *)
(* are mutants that pick a wrong image: "ranks_only" (ranks permuted, no   *)
(* slot or bit moved) and "identity" (no permutation). Each counts more    *)
(* states than the engine.                                                 *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANT Image   \* "words", as built, or "ranks_only", "identity"

Procs == 1 .. 3   \* the symmetry set: its model values
None == 0         \* a value that is not one of them
Perms == {p \in [Procs -> Procs] : \A q \in Procs : \E r \in Procs : p[r] = q}
Inv(p) == [q \in Procs |-> CHOOSE r \in Procs : p[r] = q]
P(p, v) == IF v \in Procs THEN p[v] ELSE v

\* A state: an atom x, a function f in [Procs -> {None} \cup Procs], a SUBSET s.
Perm(p, v) == [x |-> P(p, v.x), f |-> [q \in Procs |-> P(p, v.f[Inv(p)[q]])],
               s |-> {p[q] : q \in v.s}]
OrbitOf(v) == {Perm(p, v) : p \in Perms}
\* The engine's fingerprint, and the smallest over the orbit (TLC's).
Enc(v) == v.x + 4 * (v.f[1] + 4 * v.f[2] + 16 * v.f[3])
          + 256 * (IF 1 \in v.s THEN 1 ELSE 0) + 512 * (IF 2 \in v.s THEN 1 ELSE 0)
          + 1024 * (IF 3 \in v.s THEN 1 ELSE 0)
Min(S) == CHOOSE n \in S : \A m \in S : n <= m
EngineFp(v) == Min({Enc(Perm(p, v)) : p \in Perms})

\* The words. A universe is a sorted tuple; a rank is a place in it.
UX == <<None, 1, 2, 3>>   \* x's, and each slot's of f
US == <<1, 2, 3>>         \* s's: bit i for US[i]
Dom == <<1, 2, 3>>        \* f's domain, in slot order
Rank(U, v) == CHOOSE i \in DOMAIN U : U[i] = v
Bit(n, i) == (n \div (2 ^ (i - 1))) % 2
Bits(S) == 1 * (IF US[1] \in S THEN 1 ELSE 0) + 2 * (IF US[2] \in S THEN 1 ELSE 0)
           + 4 * (IF US[3] \in S THEN 1 ELSE 0)
Pack(v) == [x |-> Rank(UX, v.x), f |-> [j \in 1 .. 3 |-> Rank(UX, v.f[Dom[j]])], s |-> Bits(v.s)]
Unpack(w) == [x |-> UX[w.x], f |-> [q \in Procs |-> UX[w.f[Rank(Dom, q)]]],
              s |-> {US[i] : i \in {i \in 1 .. 3 : Bit(w.s, i) = 1}}]

\* p on words: a rank's table, a slot's move, a bit's move.
PR(p, U, r) == Rank(U, P(p, U[r]))
Slot(p, k) == Rank(Dom, Inv(p)[Dom[k]])   \* the slot that moves to slot k
MoveBits(p, n) == 1 * Bit(n, PR(Inv(p), US, 1)) + 2 * Bit(n, PR(Inv(p), US, 2))
                  + 4 * Bit(n, PR(Inv(p), US, 3))
Img(p, w) ==
  CASE Image = "words" ->
         [x |-> PR(p, UX, w.x), f |-> [k \in 1 .. 3 |-> PR(p, UX, w.f[Slot(p, k)])],
          s |-> MoveBits(p, w.s)]
    [] Image = "ranks_only" ->
         [x |-> PR(p, UX, w.x), f |-> [k \in 1 .. 3 |-> PR(p, UX, w.f[k])], s |-> w.s]
    [] Image = "identity" -> w
WordsFp(w) == Enc(Unpack(w))
PackedFp(w) == Min({WordsFp(Img(p, w)) : p \in Perms})
Canon(w) == CHOOSE i \in {Img(p, w) : p \in Perms} : WordsFp(i) = PackedFp(w)

\* The model, symmetric in Procs: q joins or leaves s, votes for a member, a vote elects x.
Succ(v) ==
  {[v EXCEPT !.s = @ \cup {q}] : q \in Procs}
  \cup {[v EXCEPT !.s = @ \ {q}] : q \in {q \in v.s : q # v.x /\ \A r \in Procs : v.f[r] # q}}
  \cup {[v EXCEPT !.f[q] = r] : q \in Procs, r \in v.s}
  \cup (IF v.x = None THEN {[v EXCEPT !.x = r] : r \in {v.f[q] : q \in Procs} \ {None}}
        ELSE {[v EXCEPT !.x = None, !.f = [q \in Procs |-> None]]})
V0 == [x |-> None, f |-> [q \in Procs |-> None], s |-> {}]

\* Both searches, a level at a time: the engine's on values, the packed one on words.
VARIABLES efront, efps, pfront, pfps
vars == <<efront, efps, pfront, pfps>>

Init == /\ efront = {V0} /\ efps = {EngineFp(V0)}
        /\ pfront = {Pack(V0)} /\ pfps = {PackedFp(Pack(V0))}

Step == LET enew == {t \in UNION {Succ(v) : v \in efront} : EngineFp(t) \notin efps}
            pnew == {w \in {Pack(t) : t \in UNION {Succ(Unpack(u)) : u \in pfront}} :
                       PackedFp(w) \notin pfps}
        IN /\ efront' = enew /\ efps' = efps \cup {EngineFp(t) : t \in enew}
           /\ pfront' = pnew /\ pfps' = pfps \cup {PackedFp(w) : w \in pnew}

Spec == Init /\ [][Step]_vars

\* The packed search keeps the engine's fingerprints: one for each orbit, the engine's count.
Counted == pfps = efps
\* Each canonical image unpacks to a permutation of its state.
Orbit == \A w \in pfront : Unpack(Canon(w)) \in OrbitOf(Unpack(w))
====
