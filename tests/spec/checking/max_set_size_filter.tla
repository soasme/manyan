---- MODULE max_set_size_filter ----
\* A filter of a record set, or of a product, larger than -maxSetSize, of
\* fewer elements itself: TLC takes their elements in turn, building
\* neither, so it is no error (Examples' CoffeeCan1000Beans). Membership
\* in the record set builds it neither.
\* options: -maxSetSize 100 -deadlock
EXTENDS Naturals
VARIABLES x, y
R == [a : 0..10, b : 0..10]
Init == /\ x \in {r \in R : r.a + r.b = 3}
        /\ y \in {p \in (0..10) \X (0..10) : p[1] = p[2]}
Next == /\ x.a > 0
        /\ x' = [x EXCEPT !.a = @ - 1]
        /\ UNCHANGED y
Inv == x \in R
====
INIT Init
NEXT Next
INVARIANT Inv
