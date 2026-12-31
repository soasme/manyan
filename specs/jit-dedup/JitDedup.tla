---- MODULE JitDedup ----
(***************************************************************************)
(* -jit's packed search decides whether a successor is new before it       *)
(* builds it: it takes the successor's fingerprint from the hashes of its  *)
(* parent's variables, kept once for the parent, and the difference of the *)
(* successor's words to the parent's; it looks that fingerprint up, and    *)
(* adds the successor (its record, its check by the invariants) only when  *)
(* it is new. The fingerprint function is the engine's, not another one,   *)
(* so a state packed and the same state boxed are one state.               *)
(*                                                                          *)
(* A state has three variables, as the layouts are: a subset a of U (the  *)
(* hash of a set is the sum of its elements' hashes, in no order, and the *)
(* number of them), a function f of two slots (the sum of its pairs'      *)
(* hashes) and an atom c. A state's fingerprint folds its variables' hashes *)
(* in the order they are declared: h = Mix(h + hash(variable)).            *)
(*                                                                          *)
(* The engine builds each successor, fingerprints its values from start    *)
(* and looks the fingerprint up. -jit keeps for the parent each variable's *)
(* hash, a's sum and size, and each pair of f; a variable the successor    *)
(* leaves as it was has the parent's hash, a set that gained or lost       *)
(* elements has the sum with their hashes added or taken away, a function  *)
(* whose slots changed has the sum with those pairs replaced. The          *)
(* difference is read from the successor's words, never taken on the       *)
(* word of the action, so that a wrong claim cannot merge two states.      *)
(* Both run on the same successors in the same order, so that the search   *)
(* is compared step by step.                                               *)
(*                                                                          *)
(* Guarantees: the fingerprint of a successor from the delta is the one of *)
(* its values (FpSame), at every step; the visited set, its order (state  *)
(* ids), each state's parent (so each trace) and the states the invariant  *)
(* is checked on are the engine's (Same), and with them the counts and    *)
(* the violation found first; a successor is built only if it is new, once *)
(* (BuiltNew). The hunts are wrong ones, each seen by one invariant:      *)
(* "stale" (the parent's hashes kept from the first parent, not made for  *)
(* each), "twice" (an element the parent had is added again), "kept" (an  *)
(* element taken away is not taken from the sum), "unchecked" (a state     *)
(* built is not checked), "early" (every successor is built before it is  *)
(* looked up).                                                              *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Order,   \* "delta", as built, or the hunts "stale", "twice", "kept", "unchecked", "early"
          BadC     \* the invariant is false for a state with c = BadC and a = U; 3 for none

U == 1 .. 3
Slots == 1 .. 2
P == 46337   \* the hash's modulus: its squares fit TLC's 32 bits

Mix(x) == LET y == x % P IN (y * y + 3 * y + 7) % P
Eh(e) == Mix(13 * e + 1)
Pair(j, v) == Mix(Mix(j + 101) * 7 + 31 * v + 5)
SumE(S) == (IF 1 \in S THEN Eh(1) ELSE 0) + (IF 2 \in S THEN Eh(2) ELSE 0) + (IF 3 \in S THEN Eh(3) ELSE 0)
SetH(sum, n) == Mix(sum + 100 * n + 5)
FnH(sum) == Mix(sum + 1006)
AtomH(c) == Mix(17 * c + 2)

\* The engine's fingerprint: each variable's hash from its values.
Fp(s) == Mix(Mix(Mix(SetH(SumE(s.a), Cardinality(s.a))) + FnH(Pair(1, s.f[1]) + Pair(2, s.f[2]))) + AtomH(s.c))

\* What -jit keeps for the parent, made once for it.
Cache(p) == [sa |-> SumE(p.a), na |-> Cardinality(p.a),
             pc |-> [j \in Slots |-> Pair(j, p.f[j])], fs |-> Pair(1, p.f[1]) + Pair(2, p.f[2]), hc |-> AtomH(p.c)]

\* The successor t's fingerprint from the parent's cache and the difference of t to the parent p.
JitFp(k, p, t) ==
    LET added == IF Order = "twice" THEN t.a ELSE t.a \ p.a
        gone == IF Order = "kept" THEN {} ELSE p.a \ t.a
        sa == k.sa + SumE(added) - SumE(gone)
        na == k.na + Cardinality(added) - Cardinality(gone)
        ha == IF t.a = p.a THEN SetH(k.sa, k.na) ELSE SetH(sa, na)
        fs == k.fs + (IF t.f[1] # p.f[1] THEN Pair(1, t.f[1]) - k.pc[1] ELSE 0)
                   + (IF t.f[2] # p.f[2] THEN Pair(2, t.f[2]) - k.pc[2] ELSE 0)
    IN Mix(Mix(Mix(ha) + FnH(fs)) + AtomH(t.c))

\* The twelve actions: each gives a successor, which may be the state itself.
NA == 12
Out(k, p) ==
    CASE k \in 1 .. 3 -> [p EXCEPT !.a = p.a \cup {k}]
      [] k \in 4 .. 6 -> [p EXCEPT !.a = p.a \ {k - 3}]
      [] k \in 7 .. 10 -> [p EXCEPT !.f[(k - 7) \div 2 + 1] = (k - 7) % 2]
      [] k = 11 -> [p EXCEPT !.c = (p.c + 1) % 3]
      [] k = 12 -> [p EXCEPT !.a = p.a \cup {1}, !.f[1] = 1 - p.f[1]]

Inv(s) == ~(s.c = BadC /\ s.a = U)

InitStates == <<[a |-> {}, f |-> <<0, 0>>, c |-> 0], [a |-> {}, f |-> <<0, 1>>, c |-> 0],
                [a |-> {}, f |-> <<1, 0>>, c |-> 0], [a |-> {}, f |-> <<1, 1>>, c |-> 0]>>
Range(sq) == {sq[i] : i \in DOMAIN sq}

VARIABLES eS, eP, eFp, eChk,    \* the engine's: states in the order found (their ids), each one's parent id (0 for none), fingerprints, states the invariant ran on
          jS, jP, jFp, jChk,    \* -jit's
          jBuilt,               \* the states -jit built
          h, k,                 \* the parent being expanded (an id), and the action
          cache                 \* -jit's hashes of that parent

vars == <<eS, eP, eFp, eChk, jS, jP, jFp, jChk, jBuilt, h, k, cache>>

Stopped == eChk # <<>> /\ ~Inv(eChk[Len(eChk)])

Init == /\ eS = InitStates /\ jS = InitStates /\ jBuilt = InitStates
        /\ eP = <<0, 0, 0, 0>> /\ jP = <<0, 0, 0, 0>>
        /\ eFp = [i \in 1 .. 4 |-> Fp(InitStates[i])] /\ jFp = eFp
        /\ eChk = InitStates /\ jChk = InitStates
        /\ h = 1 /\ k = 1 /\ cache = Cache(InitStates[1])

Step ==
    LET p == eS[h]
        t == Out(k, p)
        newE == Fp(t) \notin Range(eFp)
        newJ == JitFp(cache, p, t) \notin Range(jFp)
        last == k = NA
        nextS == IF newE THEN Append(eS, t) ELSE eS
    IN /\ ~Stopped /\ h <= Len(eS)
       /\ eS' = nextS
       /\ eP' = IF newE THEN Append(eP, h) ELSE eP
       /\ eFp' = IF newE THEN Append(eFp, Fp(t)) ELSE eFp
       /\ eChk' = IF newE THEN Append(eChk, t) ELSE eChk
       /\ jS' = IF newJ THEN Append(jS, t) ELSE jS
       /\ jP' = IF newJ THEN Append(jP, h) ELSE jP
       /\ jFp' = IF newJ THEN Append(jFp, JitFp(cache, p, t)) ELSE jFp
       /\ jChk' = IF newJ /\ Order # "unchecked" THEN Append(jChk, t) ELSE jChk
       /\ jBuilt' = IF newJ \/ Order = "early" THEN Append(jBuilt, t) ELSE jBuilt
       /\ k' = IF last THEN 1 ELSE k + 1
       /\ h' = IF last THEN h + 1 ELSE h
       /\ cache' = IF last /\ h + 1 <= Len(nextS) /\ Order # "stale" THEN Cache(nextS[h + 1]) ELSE cache

Done == (Stopped \/ h > Len(eS)) /\ UNCHANGED vars

Spec == Init /\ [][Step \/ Done]_vars

\* The fingerprint from the delta is the one of the values, for each successor.
FpSame == (~Stopped /\ h <= Len(eS)) => JitFp(cache, eS[h], Out(k, eS[h])) = Fp(Out(k, eS[h]))
\* The visited set and its order, the parents (so the traces), the checked states, the same.
Same == /\ jS = eS /\ jP = eP /\ jFp = eFp /\ jChk = eChk
\* -jit built a state only when it was new, and once.
BuiltNew == jBuilt = jS
====
