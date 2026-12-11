---- MODULE instance_lambda_body_error ----
\* As SANY: a LAMBDA of the right arity substituted for an operator is one
\* all the same where its body has an error, so only that error is given;
\* a name that fails gives SANY's arity error too. (make fuzz-lint-oracle
\* seed 1233, from modules/instance_lambda_action.)
EXTENDS Naturals
VARIABLE v
I == INSTANCE Stepper WITH Step <- LAMBDA a, b : b = a ! 1
J == INSTANCE Stepper WITH Step <- LAMBDA a, b : Foo
K == INSTANCE Stepper WITH Step <- Bar
====
