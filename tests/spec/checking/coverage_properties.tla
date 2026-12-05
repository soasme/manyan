---- MODULE coverage_properties ----
\* options: -coverage 1 -fp 0
\* Coverage of an action constraint and a constraint, true and false, and
\* of the implied properties; [Next]_v's v and what UNCHANGED keeps count
\* the steps that keep them.
EXTENDS Integers
VARIABLES a, b
Init == a \in {0, 1} /\ b = a
A == a' = (a + 1) % 4 /\ b' = b
B == b < 2 /\ b' = b + 1 /\ UNCHANGED a
C == IF a > 2 THEN a' = 0 /\ UNCHANGED b ELSE FALSE
Next == A \/ B \/ C
Spec == Init /\ [][Next]_<<a, b>>
AC == a' >= a \/ a = 3
SC == b <= 2
Pos == a >= 0
Mono == [][b' >= b]_b
====
SPECIFICATION Spec
ACTION_CONSTRAINT AC
CONSTRAINT SC
PROPERTY Pos Mono
