\* An argument forced while no variable is assigned keeps no copy of the state
\* being generated: it holds for any state, as TLC's LazyValue. Its twin,
\* argument_forced_in_assigned_target, does the same walk with a copy
\* (tests/forced_ir.py).
---- MODULE argument_forced_in_empty_target ----
EXTENDS Naturals, Sequences
VARIABLES x, y
vars == <<x, y>>
RECURSIVE Walk(_, _, _)
Walk(w_, i, m) == LET w == w_ IN
  IF w.o # "go" \/ i > m THEN w ELSE
  LET w0 == [w EXCEPT !.n = w.n + i]
  IN Walk(w0, i + 1, m)
Begin == x = 0 /\ y = 0
Move == (\A k \in 1..120 : Walk([o |-> "go", n |-> k], 1, 50).n >= 0) /\ UNCHANGED vars
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
