---- MODULE recursive_errors_go_on ----
\* SANY goes on past a RECURSIVE definition's errors: a function for an
\* operator with parameters leaves it undefined; an operator of another
\* arity keeps the declaration's for its uses.
A == LET RECURSIVE F(_)
         G == 1
         F[x \in {}] == 0
     IN 1
B == LET RECURSIVE H(_)
         K == 2
         H(a, b) == 1
     IN H(1, 2)
RECURSIVE P(_)
VARIABLE v
P(a, b) == P(a, b)
====
