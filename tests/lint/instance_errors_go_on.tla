---- MODULE instance_errors_go_on ----
\* An instance's substitution errors go on, as SANY's: a target that is
\* no declaration, one substituted twice, and each declaration left
\* unsubstituted, in the order of SANY's context of the module (its
\* java.util.Hashtable, with the built-ins of a module of its own file).
\* After them, a subexpression of a variable and [A] alone go on too.
\* (make fuzz-lint-oracle seed 1215, from higher_order_inst_level.)
---- MODULE Nested ----
CONSTANTS A, B, C, D
VARIABLES v, w
====
VARIABLE x
G(n) == x ! n
I == INSTANCE Procs WITH Wrap <- G, Val <- 1, Val <- 2
J == INSTANCE Nested WITH C <- 3
K == [I!Init] /\ Unknown
====
