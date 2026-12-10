---- MODULE leibniz_transitive ----
\* A substituted operator is non-Leibniz, as SANY finds it, through the
\* operators it calls and the instances it calls them through; Manyan saw
\* only a parameter primed or ENABLED in its own body.
VARIABLE x
I(a) == INSTANCE test212b WITH y <- a
NonL(a) == INSTANCE test212b WITH y <- ENABLED a
I6 == INSTANCE test212a WITH Op <- LAMBDA q : q, Op2 <- I!NonLeibniz
F(b) == b'
G(c) == F(c)
I7 == INSTANCE test212a WITH Op <- G, Op2 <- LAMBDA u, v : u
I8 == INSTANCE test212a WITH Op <- NonL!NoArg, Op2 <- LAMBDA u, v : u
I9 == INSTANCE test212a WITH Op <- LAMBDA q : q, Op2 <- NonL!Leibniz
H(d) == G(d) /\ TRUE
Ok == INSTANCE test212a WITH Op <- LAMBDA q : {q, x'}, Op2 <- I!Leibniz
I10 == INSTANCE test212a WITH Op <- H, Op2 <- LAMBDA u, v : u
====
