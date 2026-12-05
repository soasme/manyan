---- MODULE constant_printed_once ----
\* TLC evaluates a property's constant parts once, as it translates the
\* property at startup, and again only to name the properties a
\* counterexample violates: "ARG" twice, "ARG2" once.
EXTENDS Naturals, TLC
VARIABLE pc
F == [i \in Nat |-> FALSE]
Init == pc = 0
Next == pc < 2 /\ pc' = pc + 1
Spec == Init /\ [][Next]_pc
Prop == (pc = 1) ~> F[IF PrintT("ARG") THEN 2 ELSE 3]
Prop2 == <>(pc = 1) /\ F[IF PrintT("ARG2") THEN 2 ELSE 3] = FALSE
====
SPECIFICATION Spec
PROPERTY Prop Prop2
CHECK_DEADLOCK FALSE
