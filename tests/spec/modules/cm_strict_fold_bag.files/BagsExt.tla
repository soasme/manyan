---- MODULE BagsExt ----
LOCAL INSTANCE Integers
RECURSIVE Fold(_,_,_)
Fold(op(_,_), acc, S) == IF S = {} THEN acc ELSE LET x == CHOOSE x \in S : TRUE IN Fold(op, op(x, acc), S \ {x})
FoldBag(op(_,_), base, B) ==
    LET handle(x) == LET pow[n \in Nat \ {0}] == op(IF n = 1 THEN base ELSE pow[n-1], x) IN pow[B[x]]
    IN  Fold(op, base, {handle(x) : x \in DOMAIN B})
====
