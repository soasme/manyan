---- MODULE next_state_lambda ----
\* The same through an operator given a LAMBDA, as fuzz_meta.py found it (#1174).
EXTENDS Naturals, TLC
VARIABLES x, y
Ap6(O(_), a) == O(a)
Id9(v) == v
I11(a10) == INSTANCE Inner WITH C <- Id9((x = a10))
Init == x = 0 /\ y \in 0..1
Next == \E s \in 1..2 : x < 3 /\ x' = (x + s) % 4 /\ y' = IF (CHOOSE h12 \in I11(s)!Map : TRUE) THEN (s + (s * 2)) % 3 ELSE y
Spec == Init /\ [][Next]_<<x, y>>
P == Ap6(LAMBDA z7 : (\E q1 \in 1..2 : (CHOOSE h5 \in {((CHOOSE c2 \in 0..40 : c2 = x % 7) < ((IF (x' \leq q1) THEN y' ELSE q1) * 1))} : TRUE)), 0)
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
ACTION_CONSTRAINT P
