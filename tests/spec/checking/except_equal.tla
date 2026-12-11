---- MODULE except_equal ----
\* x' = [x EXCEPT ![k] = e] as a formula, in an action property: of a
\* function, a record and a tuple, and of a function whose domain the step
\* changed; violated by the last step.
EXTENDS Naturals
VARIABLES f, r, t, n
Init == f = [i \in 1..3 |-> 0] /\ r = [a |-> 0, b |-> 0] /\ t = <<0, 0>> /\ n = 0
Next == \/ n = 0 /\ n' = 1 /\ f' = [f EXCEPT ![2] = 1] /\ r' = [r EXCEPT !.b = 1] /\ t' = [t EXCEPT ![1] = 1]
        \/ n = 1 /\ n' = 2 /\ f' = [i \in 1..4 |-> 1] /\ UNCHANGED <<r, t>>
        \/ n = 2 /\ n' = 3 /\ f' = [f EXCEPT ![4] = 2] /\ UNCHANGED <<r, t>>
        \/ n = 3 /\ n' = 4 /\ f' = [f EXCEPT ![1] = 3] /\ UNCHANGED <<r, t>>
Step == \/ /\ n = 0 /\ f' = [f EXCEPT ![2] = 1] /\ r' = [r EXCEPT !.b = 1] /\ t' = [t EXCEPT ![1] = 1]
        \/ /\ n = 1 /\ f' # [f EXCEPT ![1] = 1]
        \/ /\ n = 2 /\ f' = [f EXCEPT ![4] = 2]
Prop == [][Step]_<<f, r, t, n>>
====
INIT Init
NEXT Next
PROPERTY Prop
