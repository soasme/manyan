---- MODULE lambda_param_taken ----
\* As SANY: a LAMBDA parameter named as a symbol in scope, or as another of
\* its parameters, is multiply-defined, at the parameter, before the
\* LAMBDA's arity errors. (make fuzz-lint seed 1214, from bag_ops.)
F(G(_), b) == G(b)
A == F(LAMBDA F : 1, 2)
B == F(LAMBDA y, y : 1, 2)
====
