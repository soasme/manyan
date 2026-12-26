"""The dyadic rationals of the community modules, those Huang's algorithm adds, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Huang/DyadicRationals.tla
"""

from Naturals import *
from Sequences import *
from TLC import ToString


def Divides(p, q):
    return any(q == p * d for d in range(1, q + 1))


def Divisors(q):
    return {d for d in range(1, q + 1) if Divides(d, q)}


def Max(S):
    return choose(x for x in S if all(y <= x for y in S))


def GCD(n, m):
    return Max(Divisors(n) & Divisors(m))


def Rational(num, den):
    return {"num": num, "den": den}


def Reduce(p):
    gcd = GCD(p.num, p.den)
    return p if gcd == 1 else Rational(p.num // gcd, p.den // gcd)


def IsDyadicRational(r):
    return any(2 ** i == r.den for i in range(0, r.den + 1))


Zero = Rational(0, 1)

One = Rational(1, 1)


def Add(p, q):
    lcn = Max({p.den, q.den})  # shortcut because dyadic!
    qq = Rational(q.num * (lcn // q.den), q.den * (lcn // q.den))
    pp = Rational(p.num * (lcn // p.den), p.den * (lcn // p.den))
    return q if p == Zero else Reduce(Rational(qq.num + pp.num, lcn))


def Half(p):
    return Reduce(Rational(p.num, p.den * 2))


def PrettyPrint(p):
    return "0" if p == Zero else ("1" if p == One else concat(concat(ToString(p.num), "/"), ToString(p.den)))
