\* options: -length 3
\* semantics: Head(<<>>) is undefined, so Inv has no value in the state
\* x = 1, which the behavior reaches: the run stops with the evaluation
\* error, as model checking does (exit 76). Apalache, for which the
\* undefined value is some value, reports a violation. (Found by FuzzTLA's
\* pbt corpus with -symbolic, where Manyan called it its own bug.)
---- MODULE invariant_eval_error ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x
Init == x = 0
Next == x' = x + 1
\* @type: Bool;
Inv == IF x = 1 THEN Head(<<>>) = 1 ELSE TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
