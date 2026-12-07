---- MODULE finite_counterexample_deadlock_post ----
\* The postconditions, here -dumpTrace's, are checked after each error: the
\* deadlock, then the property violated on the path to it, which TLC
\* reports after it.
\* options: -dumpTrace json trace.json
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
NeverThree == [](x = 1 => [](x # 3))
====
INIT Init
NEXT Next
PROPERTY NeverThree
