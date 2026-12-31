---- MODULE Seq ----
EXTENDS SequencesExt, Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == /\ Reverse(<<1,2,3>>) = <<3,2,1>>
       /\ Cons(0, <<1>>) = <<0,1>>
       /\ Snoc(2, <<1>>) = <<1,2>>
       /\ Prefixes(<<1,2>>) = {<<>>,<<1>>,<<1,2>>}
       /\ ToSet(<<1,1,2>>) = {1,2}
       /\ SetToSeqs({1,2}) = {<<1,2>>,<<2,1>>}
====
