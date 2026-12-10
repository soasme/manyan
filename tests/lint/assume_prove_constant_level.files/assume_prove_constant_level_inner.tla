---- MODULE assume_prove_constant_level_inner ----
CONSTANT D, E
P(a) == a /\ E
THEOREM ASSUME D, P(TRUE)
        PROVE  TRUE
====
