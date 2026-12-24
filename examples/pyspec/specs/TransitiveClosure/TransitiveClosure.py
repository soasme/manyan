"""Four definitions of the transitive closure of a relation, compared, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TransitiveClosure/TransitiveClosure.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *
from TLC import *


def Support(R):
    return {r[1] for r in R} | {r[2] for r in R}


def TC(R):
    S = Support(R)
    return {(s, t) for s, t in product(S, S)
            if any(Len(p) > 1 and p[1] == s and p[Len(p)] == t
                   and all((p[i], p[i + 1]) in R for i in range(1, Len(p))) for p in Seq(S))}


def TC1(R):
    def BoundedSeq(S, n):
        return union({functions(range(1, i + 1), S) for i in range(0, n + 1)})

    S = Support(R)
    return {(s, t) for s, t in product(S, S)
            if any(Len(p) > 1 and p[1] == s and p[Len(p)] == t
                   and all((p[i], p[i + 1]) in R for i in range(1, Len(p)))
                   for p in BoundedSeq(S, Cardinality(S) + 1))}


def Compose(R, T):
    SR = Support(R)
    ST = Support(T)
    return {(r, t) for r, t in product(SR, ST) if any((r, s) in R and (s, t) in T for s in SR & ST)}


def TC2(R):
    C = {n: R if n == 0 else C[n - 1] | Compose(C[n - 1], R) for n in Nat}
    return set() if R == set() else C[Cardinality(Support(R)) - 1]


def TC3(R):
    RR = Compose(R, R)
    return R if RR.issubset(R) else TC3(R | RR)


def TC4(R):
    S = Support(R)

    def TCR(T):
        r = choose(s for s in T if True)
        RR = TCR(T.difference({r}))
        return R if T == set() else RR | {(s, t) for s, t in product(S, S) if (s, r) in RR and (r, t) in RR}

    return TCR(S)


assume(all(TC1(R) == TC2(R) and TC2(R) == TC3(R) and TC3(R) == TC4(R)
           for N in range(0, 4) for R in subsets(product(range(1, N + 1), range(1, N + 1)))))


def TC5(R, S, s, t):
    CR = {(n, v): R(s, v) if n == 0 else CR[n - 1, v] or any(CR[n - 1, u] and R(u, v) for u in S)
          for n in Nat for v in S}
    return s in S and t in S and CR[Cardinality(S) - 1, t]


def Agrees(R):
    def RR(s, t):
        return (s, t) in R

    S = Support(R)
    return all(equiv(TC5(RR, S, s, t), (s, t) in TC1(R)) for s in S for t in S)


assume(all(Agrees(R) for N in range(0, 4) for R in subsets(product(range(1, N + 1), range(1, N + 1)))))
