"""Paths in a directed graph, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MisraReachability/Reachability.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *

Nodes = Constant()
Succ = Constant()
assume(Succ in functions(Nodes, subsets(Nodes)))


def IsPathFromTo(p, m, n):
    return (Len(p) > 0
            and p[1] == m and p[Len(p)] == n
            and all(p[i + 1] in Succ[p[i]] for i in range(1, Len(p) - 1 + 1)))


def ExistsPath(m, n):
    return any(IsPathFromTo(p, m, n) for p in Seq(Nodes))


def ReachableFrom(S):
    return {n for n in Nodes if any(ExistsPath(m, n) for m in S)}
