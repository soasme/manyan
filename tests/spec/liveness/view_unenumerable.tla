---- MODULE view_unenumerable ----
\* (#1221) As values/view_unenumerable for a temporal property, whose
\* counterexample holds such values.
\* options: -noGenerateSpecTE
EXTENDS Naturals
VARIABLES x, u
Init == x = 0 /\ u = <<STRING, 1>>
Next == x' = (x + 1) % 3 /\ u' = u
Spec == Init /\ [][Next]_<<x, u>> /\ WF_<<x, u>>(Next)
P == <>(x = 7)
Vw == x
====
SPECIFICATION Spec
PROPERTY P
VIEW Vw
