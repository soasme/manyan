---- MODULE trace_in_init ----
\* TLC's simulator records each state of Trace with its action, which a
\* state Init is making has none of: a NullPointerException in the Java
\* method, as TLC reports it.
\* options: -simulate num=1 -depth 3 -seed 1
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0 /\ PrintT(Trace)
Next == x < 1 /\ x' = x + 1
====
INIT Init
NEXT Next
