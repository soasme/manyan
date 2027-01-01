---- MODULE lower_unroll_budget ----
\* R calls itself twice on a test of the variable: unrolled at its known
\* arguments it would make about Fib(40) bodies. Past a budget of unrolled
\* calls lowering leaves a call to the engine, which follows one path a
\* state. Fib's arguments are known, so its value is.
EXTENDS Integers
VARIABLE x
RECURSIVE R(_), Fib(_)
R(n) == IF n > 40 THEN n ELSE IF x = n THEN R(n + 1) ELSE R(n + 2)
Fib(n) == IF n < 2 THEN n ELSE Fib(n - 1) + Fib(n - 2)
Init == x = 0
Next == x' = (x + R(0) + Fib(20)) % 5
TypeOK == x \in 0 .. 4
Two == x # 2
====
INIT Init
NEXT Next
INVARIANTS TypeOK Two
