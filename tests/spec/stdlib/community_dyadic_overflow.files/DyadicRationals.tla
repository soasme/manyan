---- MODULE DyadicRationals ----
\* A stub of CommunityModules' DyadicRationals, Reduce as TLC overrides it.
EXTENDS Integers
LOCAL Divides(p, q) == \E d \in 1..q : q = p * d
LOCAL Divisors(q) == {d \in 1..q : Divides(d, q)}
LOCAL Max(S) == CHOOSE x \in S : \A y \in S : x >= y
LOCAL GCD(n, m) == Max(Divisors(n) \cap Divisors(m))
LOCAL Reduce(p) ==
    LET gcd == GCD(p.num, p.den)
    IN  IF gcd = 1 THEN p
        ELSE [num |-> p.num \div gcd, den |-> p.den \div gcd]
Half(p) == Reduce([num |-> p.num, den |-> p.den * 2])
====
