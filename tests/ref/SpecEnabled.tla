---- MODULE SpecEnabled ----
\* A conjunct [](ENABLED Next) of the specification, an action of the
\* model with ENABLED at its top: initPlain? is false of such a model, so
\* no line may say a property proved of the specification (tsem, spec).
\* The fragment (specOk?) has no ENABLED at an action's top: P is not
\* proved at all.
EXTENDS Naturals
VARIABLE x
Next == x' = (x + 1) % 3
Spec == x = 0 /\ [][Next]_x /\ [](ENABLED Next) /\ WF_x(Next)
P == [](x < 2)
====
