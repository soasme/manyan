---- MODULE coverage_values ----
\* options: -coverage 1 -fp 0
\* Coverage of an EXCEPT's clauses, a CASE's arms and a record's fields,
\* and of a LET's definitions: in an action each reference evaluates one,
\* elsewhere the LET evaluates it once.
EXTENDS Naturals, Sequences
VARIABLES f, r, q
Init == f = [i \in 1..2 |-> 0] /\ r = [a |-> 0, b |-> 1] /\ q = <<1, 2>>
Step(k) == /\ f[k] < 2
           /\ f' = [f EXCEPT ![k] = IF f[k] = 0 THEN 1 ELSE f[k] + 1, ![3 - k] = @]
           /\ r' = [r EXCEPT !.a = CASE k = 1 -> r.a + 1 [] OTHER -> r.a, !.b = @]
           /\ UNCHANGED q
Recv == /\ q # <<>>
        /\ LET h == Head(q) IN
             /\ q' = Tail(q)
             /\ f' = [f EXCEPT ![h] = @ + h]
             /\ UNCHANGED r
Next == (\E k \in 1..2 : Step(k)) \/ Recv
Inv == [x |-> f[1], y |-> IF r.a > 5 THEN 0 ELSE 1].y = 1
Len2 == LET g == Len(q) IN g <= 2 /\ g + g >= 0
Pos == \A i \in DOMAIN f : LET v == f[i] IN v >= 0 /\ v < 9
====
INIT Init
NEXT Next
INVARIANT Inv Len2 Pos
CHECK_DEADLOCK FALSE
