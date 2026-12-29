---- MODULE InstLocalNest ----
\* An instance, with or without parameters, of a module with a LOCAL
\* definition and an instance of its own: proved as written.
EXTENDS Naturals
I(a) == INSTANCE InstLocalNestLib WITH d <- a
K == INSTANCE InstLocalNestLib WITH d <- 1
ASSUME I(100)!E = 152
ASSUME I(100)!F(20) = 81
ASSUME K!E = 53
====
