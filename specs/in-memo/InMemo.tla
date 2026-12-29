---- MODULE InMemo ----
(***************************************************************************)
(* x \in S, S a constant set, kept across states by the address of x.      *)
(* The search decodes each interned value of the states it expands once,    *)
(* at an address of its own (ids_arena) that holds it until ids_drop lets   *)
(* them all go, between two expansions; a value it makes is at a scratch    *)
(* address, reused as soon as the state is expanded. A test of x \in S      *)
(* puts x in order as it compares it (compared: a function @@ made is       *)
(* printed in order from then on). The memo keeps a test's answer by the    *)
(* address of x, with the epoch ids_drop moves, only for a decoded value:   *)
(* the same address in the same epoch is the same value, already in order.  *)
(* Each site (a test in the spec's text) has its own set, and its answers   *)
(* are its own: the memo is keyed by the site and the address. A test that  *)
(* raises an error keeps nothing (it does not return), and with -coverage   *)
(* no answer is kept, as a hit would count none of the test's costs; nor    *)
(* are liveness's decoded states (decoded_arena), which the memo does not   *)
(* know as decoded. A second check in one process starts with no memo.     *)
(*                                                                          *)
(* Guarantees: each answer is that of the test itself, and each value       *)
(* tested is left in order, as without the memo.                            *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Addrs, Vals, Sites, Set, MaxDrops,
          ByEpoch,       \* an answer kept is of its epoch only
          DecodedOnly,   \* only a decoded value's answer is kept
          BySite         \* an answer kept is of its site only

None == 0
NoMemo == [ep |-> MaxDrops + 1, in |-> FALSE, site |-> None]

VARIABLES mem, decoded, unordered, memo, epoch, last
vars == <<mem, decoded, unordered, memo, epoch, last>>

Init == /\ mem = [a \in Addrs |-> None]
        /\ decoded = [a \in Addrs |-> FALSE]
        /\ unordered = [a \in Addrs |-> FALSE]
        /\ memo = [k \in Addrs \X (Sites \cup {None}) |-> NoMemo]
        /\ epoch = 0
        /\ last = [v |-> None, site |-> None, in |-> FALSE, unordered |-> FALSE]

\* The search decodes v at a free address of ids_arena; it may be out of order.
Decode(a, v, u) == /\ mem[a] = None
                   /\ mem' = [mem EXCEPT ![a] = v]
                   /\ decoded' = [decoded EXCEPT ![a] = TRUE]
                   /\ unordered' = [unordered EXCEPT ![a] = u]
                   /\ UNCHANGED <<memo, epoch, last>>

\* A value made at a scratch address, which another made before may have held.
Make(a, v, u) == /\ ~decoded[a]
                 /\ mem' = [mem EXCEPT ![a] = v]
                 /\ unordered' = [unordered EXCEPT ![a] = u]
                 /\ UNCHANGED <<decoded, memo, epoch, last>>

\* ids_drop: the decoded values let go, their addresses free for others.
Drop == /\ epoch < MaxDrops
        /\ epoch' = epoch + 1
        /\ mem' = [a \in Addrs |-> IF decoded[a] THEN None ELSE mem[a]]
        /\ decoded' = [a \in Addrs |-> FALSE]
        /\ UNCHANGED <<unordered, memo, last>>

\* The memo: by address, and by site where BySite (else one answer for all).
Key(a, i) == IF BySite THEN <<a, i>> ELSE <<a, None>>
Keeps(a) == DecodedOnly => decoded[a]
Hit(a, i) == /\ Keeps(a)
             /\ memo[Key(a, i)] # NoMemo
             /\ ByEpoch => memo[Key(a, i)].ep = epoch

\* Site i tests mem[a] \in Set[i].
Test(a, i) == /\ mem[a] # None
              /\ IF Hit(a, i)
                   THEN /\ last' = [v |-> mem[a], site |-> i, in |-> memo[Key(a, i)].in, unordered |-> unordered[a]]
                        /\ UNCHANGED <<mem, decoded, unordered, memo, epoch>>
                   ELSE /\ last' = [v |-> mem[a], site |-> i, in |-> mem[a] \in Set[i], unordered |-> FALSE]
                        /\ unordered' = [unordered EXCEPT ![a] = FALSE]
                        /\ memo' = IF Keeps(a) THEN [memo EXCEPT ![Key(a, i)] = [ep |-> epoch, in |-> mem[a] \in Set[i], site |-> i]] ELSE memo
                        /\ UNCHANGED <<mem, decoded, epoch>>

Next == \/ \E a \in Addrs, v \in Vals, u \in BOOLEAN : Decode(a, v, u) \/ Make(a, v, u)
        \/ Drop
        \/ \E a \in Addrs, i \in Sites : Test(a, i)

Spec == Init /\ [][Next]_vars

\* The configs' sets: site 1 tests for {1}, site 2 for {2}.
TwoSets == [i \in {1, 2} |-> {i}]

\* The answer is the test's own.
Right == last.v # None => last.in = (last.v \in Set[last.site])
\* The value tested is in order after, as the test leaves it.
Ordered == ~last.unordered
====
