---- MODULE lower_subset_minus ----
\* Blocks of 1..4 are split, merged and dropped: each action is a chain of
\* \ {...} and \cup {...} on the variable, written in its words, with no set
\* of sets made as a value.
\* lowered: none given up
EXTENDS Naturals
VARIABLE blocks
Init == blocks = {{1, 2, 3, 4}}
Split == \E b \in blocks : \E s \in SUBSET b :
           s # {} /\ s # b /\ blocks' = (blocks \ {b}) \cup {s, b \ s}
Merge == \E a, b \in blocks : a # b /\ blocks' = (blocks \ {a, b}) \cup {a \cup b}
Drop == \E a \in blocks : blocks' = blocks \ {a}
Next == Split \/ Merge \/ Drop
TypeOK == blocks \subseteq SUBSET (1 .. 4)
====

INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
