---- MODULE SeqBad ----
EXTENDS SequencesExt, Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Inv == /\ x < 3 /\ Reverse(<<1,2>>) = <<2,1>>
====
