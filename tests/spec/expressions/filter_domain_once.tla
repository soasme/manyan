---- MODULE filter_domain_once ----
\* A function over a filtered record set or product runs the filter once on
\* each element, as TLC: the output of PrintT counts them. (#1870)
EXTENDS Naturals, TLC
VARIABLE z
Init == z = <<[x \in {r \in [a : {1,2}] : PrintT(r)} |-> 1],
              [x \in {p \in {1,2} \X {3} : PrintT(p)} |-> 1],
              [<<a, b>> \in {p \in {4} \X {5} : PrintT(p)} |-> a + b]>>
Next == UNCHANGED z
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
