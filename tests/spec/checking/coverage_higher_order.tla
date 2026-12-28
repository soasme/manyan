---- MODULE coverage_higher_order ----
\* -coverage counts under a higher-order operator: the body of a LAMBDA, or
\* of an operator given by name, under each application of the parameter
\* and as the argument; none under a standard module's override.
\* options: -coverage 1 -fp 0
EXTENDS Naturals, Sequences
VARIABLE n
H == INSTANCE coverage_higher_order_apply
Apply(Op(_), a) == Op(a)
Pass(Op(_), a) == Apply(Op, a)
Big(v) == IF v > 1 THEN TRUE ELSE v >= 0
Init == n = 0
Next == n < 3 /\ n' = n + 1
Lambda == Apply(LAMBDA v: IF v > 1 THEN TRUE ELSE v >= 0, n)
Named == Apply(Big, n)
Passed == Pass(LAMBDA v: IF v > 1 THEN TRUE ELSE v >= 0, n)
Override == Len(SelectSeq(<<n, 1, 2>>, LAMBDA v: v > 1 /\ n >= 0)) >= 0
Instanced == H!Apply(Big, n)
====
INIT Init
NEXT Next
INVARIANT Lambda Named Passed Override Instanced
CHECK_DEADLOCK FALSE
