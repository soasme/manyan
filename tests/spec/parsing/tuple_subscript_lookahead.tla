---- MODULE tuple_subscript_lookahead ----
\* semantics: [<<...>> and {<<...>> holding <<A>>_v are no bound, whatever \in follows a later >>; SANY's matchFcnConst does not count >>_ (sany-004)
\* SANY rejects both conjuncts; Manyan accepts both.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Inv == /\ << [<< ENABLED <<x' = 1 - x>>_x >> EXCEPT ![1] = FALSE] >> \in {<<<<FALSE>>>>}
       /\ << {<< ENABLED <<x' = 1 - x>>_x >>} >> \in {<<{<<TRUE>>}>>}
====
SPECIFICATION Spec
INVARIANT Inv
