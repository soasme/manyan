---- MODULE label_param_errors_all ----
\* SANY goes on past each error in a label's parameters: each illegal one,
\* each repeat, each missing, then the extra, and past the label.
\* (FuzzTLA-style generated modules in make fuzz-lint-oracle.)
P == \A a \in {1}, b \in {2} : l(a, a, a, c, d) :: a = b
Q == \A x \in {1} : m(x, y) :: x = 1
R == undefined
====
