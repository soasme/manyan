---- MODULE alias_level_primed_at_last_state ----
\* At a behavior's last state TLC's next state is that one, of its level. (#862)
EXTENDS Naturals, TLC
VARIABLE a
I == a = 0
N == a' = a + 1
P == a < 2
Al == [a |-> a, lv |-> TLCGet("level")', an |-> IF ENABLED N THEN a' ELSE 0]
====
INIT I
NEXT N
INVARIANT P
ALIAS Al
