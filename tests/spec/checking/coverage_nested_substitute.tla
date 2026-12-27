---- MODULE coverage_nested_substitute ----
(* An instanced definition called inside a property: a substituted
   variable's unprimed reads count once per application of it, as TLC. *)
\* options: -coverage 1
EXTENDS Naturals
VARIABLES a

I == INSTANCE CoverageSubstituted

Init == a = 0
Next == I!Up
Prop == I!IInit /\ [][\A i \in 1..2 : I!Up]_a
====
INIT Init
NEXT Next
PROPERTY Prop
CHECK_DEADLOCK FALSE
