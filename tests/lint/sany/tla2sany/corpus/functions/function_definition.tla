\* SANY: test/tla2sany/corpus/functions.txt, "Function Definition"

---- MODULE function_definition ----
f[x \in Nat] == x
f[x, y \in Nat] == x
f[x, y \in Nat, z \in Real] == x
f[x \in [Nat -> (Nat)]] == x
====

