\* options: -workers 4
\* Registers only a successor's invariant sets, which the search alone sets:
\* TLCGet("all") holds them, where it failed as undefined (#1486). One set to
\* one value is in each worker's, as TLC's; a count adds up to what was set,
\* its split the scheduling's. A count ASSUME did not start has one entry
\* here, where TLC's has each worker's, so only its sum is checked.
---- MODULE register_all_invariant_only ----
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLES x, d
ASSUME TLCSet(6, 0)
Init == x \in 1..1000 /\ d = 0
Next == d < 3 /\ d' = d + 1 /\ x' = x
Inv == CASE d = 1 -> TLCSet(8, 1) /\ TLCSet(7, TLCGetOrDefault(7, 0) + 1)
                   /\ TLCSet(6, TLCGet(6) + 1)
         [] d = 2 -> TLCSet(9, 2)
         [] OTHER -> TRUE
RECURSIVE Sum(_, _)
Sum(s, i) == IF i > Len(s) THEN 0 ELSE s[i] + Sum(s, i + 1)
Post == LET a == TLCGet("all") n == TLCGet("config").worker
        IN /\ a[8] = [i \in 1..n |-> 1] /\ a[9] = [i \in 1..n |-> 2]
           /\ Len(a[6]) = n /\ Sum(a[6], 1) = 1000
           /\ Sum(a[7], 1) = 1000
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
POSTCONDITION Post
