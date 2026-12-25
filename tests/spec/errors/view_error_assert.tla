---- MODULE view_error_assert ----
\* An Assert failing in the VIEW is TLC's EvalException, plainly.
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE floor
Begin == floor = 1
Tick == floor < 3 /\ floor' = floor + 1
Shape == <<Assert(floor = 1, "too high"), floor>>
====
INIT Begin
NEXT Tick
VIEW Shape
