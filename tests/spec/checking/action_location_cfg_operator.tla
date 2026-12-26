---- MODULE action_location_cfg_operator ----
\* A definition calling a constant operator the configuration replaces is one
\* action where it is named: TLC fails to split it (#846).
CONSTANT Move(_, _)
VARIABLE a
M1(o, n) == n = 1
I == a = 0
Go == Move(a, a')
S == I /\ [][Go]_a /\ WF_a(Go)
L == []<>(a = 0)
====
SPECIFICATION S
PROPERTY L
CONSTANT Move <- M1
