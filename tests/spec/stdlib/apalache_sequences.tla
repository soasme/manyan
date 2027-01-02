---- MODULE apalache_sequences ----
\* MkSeq, FunAsSeq, SetAsFun, Repeat and the two folds, as the manual gives them.
EXTENDS Naturals, Sequences, Apalache
VARIABLE n
Double(i) == 2 * i
Add(a, b) == a + b
Cat(s, e) == Append(s, e)
Init == n \in 0..4
Next == UNCHANGED n
Inv ==
    /\ MkSeq(3, Double) = <<2, 4, 6>>
    /\ MkSeq(0, Double) = <<>>
    /\ Len(MkSeq(n, Double)) = n
    /\ LET sq == [x \in 1..5 |-> x * x] IN
         /\ FunAsSeq(sq, 3, 3) = <<1, 4, 9>>
         /\ Head(FunAsSeq(sq, 3, 3)) = 1
         /\ FunAsSeq(sq, 2, 5) = <<1, 4>>
         /\ FunAsSeq(sq, 5, 3) = <<1, 4, 9>>
         /\ FunAsSeq(sq, 0, 5) = <<>>
         /\ Len(FunAsSeq(sq, n, 4)) = n
    /\ FunAsSeq([x \in 1..3 |-> x], 3, 7) = <<1, 2, 3>>
    /\ SetAsFun({<<1, 2>>, <<3, 4>>}) = [x \in {1, 3} |-> x + 1]
    /\ SetAsFun({}) = [x \in {} |-> x]
    /\ LET F == SetAsFun({<<1, 2>>, <<1, 3>>, <<1, 4>>}) IN DOMAIN F = {1} /\ F[1] \in {2, 3, 4}
    /\ Repeat(LAMBDA a, i : a + 1, 0, 5) = 5
    /\ Repeat(LAMBDA a, i : a + i, 5, 0) = 15
    /\ Repeat(LAMBDA a, i : a + i, n, 0) = (n * (n + 1)) \div 2
    /\ ApaFoldSet(Add, 0, 1..n) = (n * (n + 1)) \div 2
    /\ ApaFoldSet(Add, 10, {}) = 10
    /\ ApaFoldSeqLeft(Cat, <<>>, <<3, 1, 2>>) = <<3, 1, 2>>
    /\ ApaFoldSeqLeft(LAMBDA a, e : a * 10 + e, 0, <<1, 2, 3>>) = 123
====
INIT Init
NEXT Next
INVARIANT Inv
