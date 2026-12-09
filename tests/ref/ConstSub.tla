---- MODULE ConstSub ----
\* A constant subscript: priming leaves a constant alone, whatever its
\* value, so UNCHANGED (1 \div 0) and [A]_(1 \div 0) are TRUE. A
\* constant side decides /\ or \/, whatever the other side's value.
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == [][x' > x]_(1 \div 0)
Q == [][~<<x' < x>>_(1 \div 0)]_x
R == <>(FALSE /\ [](Head(<<>>) = x))
S == FALSE => []<>(Head(<<>>) = x)
====
