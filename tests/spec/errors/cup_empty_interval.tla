---- MODULE cup_empty_interval ----
\* {} \cup S is S as it is (SetEnumValue.cup): an interval stays one, as
\* the error naming Seq(S) prints it.
EXTENDS Naturals, Sequences, TLC
ASSUME PrintT([a |-> [x \in {0, 2} |-> 1]] \in [a : Seq({} \cup (2..3))])
====
