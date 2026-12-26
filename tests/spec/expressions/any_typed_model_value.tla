---- MODULE any_typed_model_value ----
\* TLC's Any, asked whether it is a typed model value, says no without an
\* error; the model value asked whether it is Any is an error. (#821)
EXTENDS TLC, TLCExt
CONSTANT p_one
ASSUME PrintT(<<Any # p_one, Any = p_one, p_one \in Any, p_one \in {Any}>>)
ASSUME PrintT(<<{Any} # {p_one}, <<Any>> # <<p_one>>>>)
ASSUME PrintT(p_one # Any)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
CONSTANT p_one = p_one
