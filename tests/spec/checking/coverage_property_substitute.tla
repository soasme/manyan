---- MODULE coverage_property_substitute ----
(* In a property that is a definition of an instanced module, a substituted
   variable's unprimed reads count once per evaluation, as TLC, which caches
   its value; each primed read counts. *)
\* options: -coverage 1
EXTENDS Naturals
VARIABLES a

I == INSTANCE CoverageSubstituted

Init == a = 0
Next == I!Up
Prop == I!ISpec
====
INIT Init
NEXT Next
PROPERTY Prop
CHECK_DEADLOCK FALSE
