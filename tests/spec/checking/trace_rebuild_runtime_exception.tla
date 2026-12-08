---- MODULE trace_rebuild_runtime_exception ----
\* (warpspec-005) As trace_rebuild_violation, but the step fails applying a
\* tuple outside its domain, which TLC throws as a TLCRuntimeException, not
\* as an EvalException, and names as a java.lang.RuntimeException.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ (x' = 1 \/ x' = <<1>>[2])
Inv == x # 1
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
