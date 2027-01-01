\* An argument forced where a variable is assigned keeps a copy of the state
\* being generated, to hold for the states that have what was assigned. The twin
\* of argument_forced_in_empty_target, which does the same walk with no copy
\* (tests/forced_ir.py).
---- MODULE argument_forced_in_assigned_target ----
EXTENDS Naturals, Sequences
VARIABLES x, y
vars == <<x, y>>
RECURSIVE Walk(_, _, _)
Walk(w_, i, m) == LET w == w_ IN
  IF w.o # "go" \/ i > m THEN w ELSE
  LET w0 == [w EXCEPT !.n = w.n + i]
  IN Walk(w0, i + 1, m)
Begin == x = 0 /\ y = 0
Move == x' = x /\ (\A k \in 1..120 : Walk([o |-> "go", n |-> k], 1, 50).n >= 0) /\ UNCHANGED y
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
