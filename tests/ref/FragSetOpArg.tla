---- MODULE FragSetOpArg ----
\* SUBSET passed as an operator argument is the lambda `LAMBDA a : SUBSET a`, whose body is a set expression, so the operator
\* parameter it is bound to is a set: Ap(SUBSET, {n}) and F(SUBSET) are sets (Kinds.setPar, SetE.call).
EXTENDS Naturals
VARIABLE n
Init == n = 1
Next == n < 3 /\ n' = n + 1
Ap(Op(_), x) == Op(x)
F(Op(_)) == Op({1})
Arg1 == Ap(SUBSET, {n}) = SUBSET {n}
Arg2 == F(SUBSET) = {{}, {1}}
Arg3 == {n} \in Ap(SUBSET, {n})
ASSUME Ap(SUBSET, {1}) = {{}, {1}}
ASSUME F(SUBSET) = {{}, {1}}
====
