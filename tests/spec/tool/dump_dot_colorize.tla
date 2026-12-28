---- MODULE dump_dot_colorize ----
\* -dump dot,colorize: TLC's edge colours and its legend of the actions (#1259).
\* options: -dump dot,colorize,actionlabels,snapshot g
EXTENDS Integers, Sequences
VARIABLES x, y
Init == x \in {0, 5} /\ y = <<>>
A == x < 3 /\ x' = x + 1 /\ y' = y
B(k) == Len(y) < 2 /\ y' = Append(y, k) /\ x' = x
Zed == x = 2 /\ x' = 0 /\ UNCHANGED y
Next == A \/ (\E k \in {"a", "b"} : B(k)) \/ Zed
C1 == x < 3
C2 == Len(y) # 2
AC == x' # 2 \/ y = <<>>
====
INIT Init
NEXT Next
CONSTRAINT C1 C2
ACTION_CONSTRAINT AC
CHECK_DEADLOCK FALSE
