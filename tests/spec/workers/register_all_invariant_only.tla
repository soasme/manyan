\* options: -workers 4
\* Registers only a successor's invariant sets: TLCGet("all") holds them,
\* where it failed as undefined (#1486). Which workers set one is the
\* scheduling's, as TLC's; a count adds up to what was set.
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
        IN /\ \A i \in DOMAIN a[8] : a[8][i] = 1
           /\ \A i \in DOMAIN a[9] : a[9][i] = 2
           /\ Len(a[8]) <= n /\ Len(a[6]) = n /\ Sum(a[6], 1) = 1000
           /\ Sum(a[7], 1) = 1000
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
POSTCONDITION Post
