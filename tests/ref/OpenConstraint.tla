---- MODULE OpenConstraint ----
\* F -+-> G with a CONSTRAINT: where G holds of the specification, so does F -+-> G.
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = x + 1]_x
Small == x < 3
\* G holds at the states outside the constraint too
Safe == <>(x = 5) -+-> [](x >= 0)
\* TLC checks the state outside the constraint against G: G is violated, and F -+-> G is not decided
Cut == [](x < 3) -+-> [](x < 2)
====
