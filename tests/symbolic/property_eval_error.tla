\* options: -length 3
\* semantics: Head(<<>>) is undefined, so P has no value on a behavior
\* that reaches x = 1: the run stops with the evaluation error, as model
\* checking does, not with a violation, which Apalache reports, for which
\* the undefined value is some value. (Manyan called it its own bug.)
---- MODULE property_eval_error ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x
Init == x = 0
Next == x' = (x + 1) % 3
\* @type: Bool;
P == [](IF x = 1 THEN Head(<<>>) = 1 ELSE TRUE)
====
INIT Init
NEXT Next
PROPERTY P
