"""The reachability lemmas, tried on many graphs, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MisraReachability/ReachabilityTest.tla
"""

from Integers import *
from FiniteSets import *
from TLC import RandomElement, maps_to, override

Nodes = Constant()
SuccSet = Constant()


def P(Succ):
    return instance("ReachabilityProofs", Succ=Succ)


Test = (all(P(Succ).Reachable0() for Succ in SuccSet),
        all(P(Succ).Reachable1() for Succ in SuccSet),
        all(P(Succ).Reachable2() for Succ in SuccSet),
        all(P(Succ).Reachable3() for Succ in SuccSet))

SuccSet1 = functions(Nodes, subsets(Nodes))


def RandomSucc(x):
    def RS(F, D):
        d = choose(d for d in D if True)
        S = RandomElement(subsets(Nodes))
        return F if D == set() else RS(override(F, maps_to(d, S)), D.difference({d}))

    return RS((), Nodes)


def SuccSet2(n):
    return {RandomSucc(i) for i in range(1, n + 1)}
