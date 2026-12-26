"""The lemmas about reachability, without their proofs, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MisraReachability/ReachabilityProofs.tla
"""

from Reachability import *


def Reachable0():
    return all(all(n in ReachableFrom(S) for n in S) for S in subsets(Nodes))


def Reachable1():
    return all(implies(all(Succ[n].issubset(S | T) for n in S), S | ReachableFrom(T) == ReachableFrom(S | T))
               for S in subsets(Nodes) for T in subsets(Nodes))


def Reachable2():
    return all(all(ReachableFrom(S) == ReachableFrom(S | Succ[n]) and n in ReachableFrom(S) for n in S)
               for S in subsets(Nodes))


def Reachable3():
    return ReachableFrom(set()) == set()
