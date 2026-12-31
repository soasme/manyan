---- MODULE coverage_lazy_fcn ----
(* A function applied as it is built is kept lazy, so its domain is not
   enumerated and -coverage counts no cost for it, as TLC.
   Its body counts under its constructor. One whose domain or value is
   taken is made, and costs its domain. *)
\* options: -coverage 1
EXTENDS Naturals
VARIABLES x, y, z, w

F == [i \in {1, 2} |-> x + i]
G(k) == [i \in {1} |-> i + k]
H == [i \in {1} |-> [j \in {1, 2} |-> j + x]]

Init == x = 0 /\ y = 0 /\ z = 0 /\ w = 0
Next ==
  /\ x' = 1
  /\ y' = F[1] + F[2] + G(x)[1] + [i \in {3} |-> i][3]
  /\ (F'[1] > 0 \/ TRUE)
  /\ z' = <<DOMAIN F, F>>
  /\ w' = H[1]
Inv == F[1] > x
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
