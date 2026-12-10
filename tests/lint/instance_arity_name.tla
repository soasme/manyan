---- MODULE instance_arity_name ----
\* I(D)!Twice applied to nothing: SANY names it by the path, I!Twice.
\* (make fuzz-lint-oracle, a mutation of operator_param_forward.)
EXTENDS Naturals
Double(x) == 2 * x
I(F(_)) == INSTANCE Shifted WITH G <- F
ASSUME I(Double)!Twice - 1 = 4
====
