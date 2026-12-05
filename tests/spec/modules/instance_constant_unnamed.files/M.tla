---- MODULE M ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
D == PrintT(<<"D", C>>) /\ C
E == PrintT(<<"E", C>>)
F(a) == PrintT(<<"F", a>>)
G == PrintT(<<"G", x>>)
====
