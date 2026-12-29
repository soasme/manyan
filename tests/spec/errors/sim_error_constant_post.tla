\* A constant POSTCONDITION after an error stops a simulation: TLC exits 151
\* (#1597).
\* options: -simulate num=1
---- MODULE sim_error_constant_post ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ 1 \div 0 = 0
Post == TRUE
====
INIT Init
NEXT Next
POSTCONDITION Post
