---- MODULE fold_function_wrong_argument ----
\* FoldFunction over a value that is no function.
EXTENDS Integers, Functions, TLC
Sum(a, b) == a + b
ASSUME PrintT(FoldFunction(Sum, 0, 5))
VARIABLE n
Init == n = 0
Next == UNCHANGED n
====
INIT Init
NEXT Next
