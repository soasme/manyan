---- MODULE FragSetOps ----
\* A `LET` operator whose body is SUBSET, \X, [A -> B] or a record set is a set operator, as a definition of the module is
\* (`kindsOfGen`): ref keeps what it returns unevaluated, as it does `SUBSET {n}` written out, and compares it as a set.
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Subset == LET P(k) == SUBSET {k} IN P(n) = {{}, {n}}
FunSet == LET F(k) == [{1} -> {k}] IN F(n) = {<<n>>}
RecordSet == LET R(k) == [a : {k}] IN R(n) = {[a |-> n]}
Product == LET X(k) == {1} \X {k} IN X(n) = {<<1, n>>}
ProductArg == LET X(T) == {1} \X T IN X({n}) = {<<1, n>>}
IdProduct == LET Id(T) == T IN Id({1} \X {n}) = {<<1, n>>}
IdRecord == LET Id(T) == T IN Id([a : {n}]) = {[a |-> n]}
Wrong == LET P(k) == SUBSET {k} IN P(n) = {{}, {n + 1}}
====
