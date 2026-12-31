---- MODULE marks ----
\* A model marked as a test harness marks one, to see what runs (#1697):
\* each step of a loop sets a register the first time it runs, and the action
\* reads the loop's result through a LET's name several times.
EXTENDS Naturals, Sequences, TLC
CONSTANTS N, Max
VARIABLES cs, total
ASSUME TLCSet(1, 0) /\ TLCSet(2, 0) /\ TLCSet(3, 0)
Marked(k) == TLCGet(k) = 1 \/ TLCSet(k, 1)
RECURSIVE Bump(_, _, _)
Bump(w_, j, i) == LET w == w_ IN
  IF j > Len(w.cs) THEN w ELSE
  LET r == LET m == [w EXCEPT !.out = Append(w.out, IF j = i THEN w.cs[j] + 1 ELSE w.cs[j])]
           IN IF Marked(1) THEN m ELSE m
  IN Bump(r, j + 1, i)
RECURSIVE Add(_, _)
Add(w_, j) == LET w == w_ IN
  IF j > Len(w.cs) THEN w ELSE
  LET r == LET m == [w EXCEPT !.total = w.total + w.cs[j]]
           IN IF Marked(2) THEN m ELSE m
  IN Add(r, j + 1)
Run(i) == LET st == [cs |-> cs, total |-> total, out |-> <<>>] IN
  LET b == Bump(st, 1, i) IN
  LET s == Add([b EXCEPT !.cs = b.out, !.total = 0], 1) IN
  IF Marked(3) THEN s ELSE s
Init == cs = [k \in 1..N |-> 0] /\ total = 0
Inc(i) ==
  /\ LET r == Run(i) IN
     /\ cs[i] < Max
     /\ r.total > 0 /\ r.total <= N * Max
     /\ cs' = r.cs
     /\ total' = r.total
Step == \E i \in 1..N : Inc(i)
Next == \/ Step
Bounded == \A k \in 1..N : cs[k] <= Max
====
CONSTANTS N = 5 Max = 5
INIT Init
NEXT Next
INVARIANT Bounded
CHECK_DEADLOCK FALSE
