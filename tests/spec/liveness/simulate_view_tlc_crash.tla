\* options: -deadlock -fp 0 -seed 33 -depth 3 -simulate num=5
\* semantics: TLC crashes printing this counterexample, which is longer than
\* the behavior (ArrayIndexOutOfBoundsException), after the same four states.
---- MODULE simulate_view_tlc_crash ----
\* Where TLC crashes under a VIEW, each step is named by an action that takes it.
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
V == <<x % 2, y>>
Init == x \in 0..1 /\ y = 0
A == x' = (x + 1) % 3 /\ y' = y
B == x' = 0 /\ y' = y
C == x' \in 0..2 /\ y' = y
Next == A \/ B \/ C
Lt == [](x = y) \/ <>(x % 2 = 0 /\ [](x = y))
FairLt == SF_vars(B) => Lt
====
VIEW V
INIT Init
NEXT Next
PROPERTY FairLt
