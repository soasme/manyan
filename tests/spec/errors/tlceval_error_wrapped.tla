---- MODULE tlceval_error_wrapped ----
\* An error of TLCEval's argument is wrapped in its Java method, as TLC does.
EXTENDS Integers, TLC
VARIABLE x
Init == x = TLCEval([a |-> 1].zz)
Next == x' = x
====
INIT Init
NEXT Next
