---- MODULE operand_grouping ----
\* (apalache-printer-001..005, -007, -008, -011) Operands that need their
\* parentheses: \cdot under =, a set prefix beside \X, a negative after ^,
\* UNCHANGED and ENABLED of a comparison, unbounded binders, subscripts that
\* are no name, a label inside \o, a LET as an operand, LET arguments.
EXTENDS Integers, Sequences
VARIABLE x
S == {{1}, {2}}
f == [i \in {1, 2} |-> i]
Cdot == x = ((x' = x) \cdot (x' = x))
UnionX == (UNION S) \X {3}
DomainX == (DOMAIN f) \X {3}
XSubset == {3} \X (SUBSET {1})
UnionOfX == UNION ({{1}} \X {{2}})
Pow == 2 ^ (-1 + 2) + (-2) ^ 2 - (-(2 ^ 2))
NegNeg == -(-106)
Unchanged == UNCHANGED (x = FALSE)
Enabled == ENABLED (x' = 1)
Choose == CHOOSE y : TRUE
Forall == (\A y : FALSE) \/ (\E y : FALSE) \/ TRUE
Angle == <<FALSE>>_FALSE
Square == [FALSE]_(Head(<<1>>))
Fair == WF_(0)(FALSE) /\ SF_(x + 1)(x' = x)
Label == <<>> \o (label0 :: (<<>> \o <<>>)) \in {}
LetMinus == 0 - (LET Local == 0 IN 0) < 0
LetSubset == ((LET L == {1} IN L) \subseteq {1}) /\ FALSE
LetEq == x = (LET L(p, q) == p IN L(1, 2)) /\ x = 0
LetImplies == <<1>> = (LET K == <<1>> IN K) => FALSE
LetArgs == SubSeq(LET L == FALSE IN <<1, 2>>, 1, Len(LET L == FALSE IN <<1, 2>>))
====
