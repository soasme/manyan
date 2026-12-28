\* options: -workers 4
\* #1488: a successor's invariant counts in the worker that claimed it, as
\* TLC's worker checks it: TLCGet("all") has each worker's count, and a
\* postcondition reads worker 0's own. The split is the scheduling's.
---- MODULE register_invariant_strict_tlc ----
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLES x, d
Init == x \in 1..20000 /\ d = 0
Next == d < 3 /\ d' = d + 1 /\ x' = x
Inv == d # 1 \/ TLCSet(7, TLCGetOrDefault(7, 0) + 1)
Sum(s) == LET R[i \in 0..Len(s)] == IF i = 0 THEN 0 ELSE R[i - 1] + s[i] IN R[Len(s)]
Post == LET a == TLCGet("all")[7] IN
          /\ Len(a) <= TLCGet("config").worker
          /\ Sum(a) = 20000
          /\ TLCGet(7) = a[1]
====
INIT Init
NEXT Next
INVARIANT Inv
POSTCONDITION Post
CHECK_DEADLOCK FALSE
