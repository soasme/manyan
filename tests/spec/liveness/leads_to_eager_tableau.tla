---- MODULE leads_to_eager_tableau ----
\* Unlike []b ~> []Q, b ~> []Q has a tableau node with ~Q alone, which TLC
\* evaluates even when b is always FALSE (manyan-017).
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLES x, b
Init == x = 0 /\ b = FALSE
Next == x < 2 /\ x' = x + 1 /\ b' = FALSE
Spec == Init /\ [][Next]_<<x, b>>
Prop == b ~> [](Head(<<>>) = x)
====
SPECIFICATION Spec
PROPERTY Prop
