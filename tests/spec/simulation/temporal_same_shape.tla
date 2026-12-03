---- MODULE temporal_same_shape ----
\* A temporal property checked on each behavior with its own values: the
\* second behavior, x going to 2, has the shape of the first, y going to
\* 1, whose values Manyan kept, and so missed the violation.
\* options: -simulate num=2 -depth 2 -seed 579
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x' = x + 1 /\ y' = y
        \/ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_<<x, y>>
Small == []<>(x < 2)
====
SPECIFICATION Spec
PROPERTY Small
