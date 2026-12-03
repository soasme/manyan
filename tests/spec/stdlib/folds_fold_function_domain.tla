---- MODULE folds_fold_function_domain ----
\* FoldFunctionOnSet applies the function outside its domain in its Java,
\* which reports the error with the method.
EXTENDS Naturals, Functions, TLC
ASSUME PrintT(FoldFunctionOnSet(LAMBDA x, y : x + y, 0, <<1, 4, 9>>, {1, 4}))
====
