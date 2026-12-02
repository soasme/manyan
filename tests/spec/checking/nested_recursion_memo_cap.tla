---- MODULE nested_recursion_memo_cap ----
\* A recursive operator called from another, with more than 64 different
\* records: its LET binding is evaluated once, not on every read (#43).
EXTENDS Integers, Sequences
VARIABLES x, y
RECURSIVE Inner(_)
Inner(w_) == LET w == w_ IN
  IF w.j <= 0 THEN w ELSE Inner([w EXCEPT !.j = w.j - 1])
RECURSIVE Outer(_)
Outer(w_) == LET w == w_ IN
  IF w.i > Len(w.s) THEN w ELSE
  LET b == Inner([w EXCEPT !.j = w.i]) IN Outer([b EXCEPT !.i = b.i + 1])
Init == x \in UNION {[1..n -> 0..2] : n \in 0..4} /\ y = Outer([s |-> x, i |-> 1, j |-> 0]).i
Next == UNCHANGED <<x, y>>
====
INIT Init
NEXT Next
