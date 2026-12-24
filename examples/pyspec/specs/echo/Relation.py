"""Operators on relations, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/echo/Relation.tla
"""

from Naturals import *
from FiniteSets import *


def IsReflexive(R, S):
    return all(R[x, x] for x in S)


def IsIrreflexive(R, S):
    return all(not R[x, x] for x in S)


def IsSymmetric(R, S):
    return all(equiv(R[x, y], R[y, x]) for x in S for y in S)


def IsAsymmetric(R, S):
    return all(not (R[x, y] and R[y, x]) for x in S for y in S)


def IsTransitive(R, S):
    return all(implies(R[x, y] and R[y, z], R[x, z]) for x in S for y in S for z in S)


def TransitiveClosure(R, S):
    N = Cardinality(S)
    trcl = {n: {(x, y): R[x, y] if n == 0 else
                (trcl[n - 1][x, y] or any(trcl[n - 1][x, z] and trcl[n - 1][z, y] for z in S))
                for x in S for y in S}
            for n in Nat}
    return trcl[N]


def ReflexiveTransitiveClosure(R, S):
    trcl = TransitiveClosure(R, S)
    return {(x, y): x == y or trcl[x, y] for x in S for y in S}


def IsConnected(R, S):
    rtrcl = ReflexiveTransitiveClosure(R, S)
    return all(rtrcl[x, y] for x in S for y in S)
