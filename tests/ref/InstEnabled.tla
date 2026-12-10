---- MODULE InstEnabled ----
\* ENABLED in an instance takes the instance's variables as its own, by
\* name (Specifying Systems 17.8): there x' and y' are apart, though x
\* and y both stand for z. TLC and Manyan agree.
VARIABLE z
I == INSTANCE InstEnabledN WITH x <- z, y <- z
K == INSTANCE InstEnabledP WITH a <- z
Init == z = 0
Next == UNCHANGED z
Spec == Init /\ [][Next]_z
E == I!E
EU == I!EU
EA == I!EA
Nested == K!E2
\* an action passed in keeps its own z': \E z', x' : z' = 5 /\ x' = 6
F(w) == z' = 5 /\ w' = 6
Try == I!Try(F)
\* written here, ENABLED substitutes plainly: z' = 5 /\ z' = 6 is FALSE
Direct == ENABLED F(z)
Outer == ~ENABLED I!Act
\* an argument written in ENABLED is ENABLED's (x' apart from y'), one
\* passed into an operator whose body is ENABLED is not (tlc/test57)
EP == I!EP
ES == ~I!ES
\* WF of an action always enabled (x' and y' apart) and never taken
Fair == I!Fair
====
