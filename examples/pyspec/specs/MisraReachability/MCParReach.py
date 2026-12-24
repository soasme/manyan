"""The model of ParReach.py, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MisraReachability/MCParReach.tla
"""

from ParReach import *

ConnectedToSomeButNotAll = choose(succ for succ in functions(Nodes, subsets(Nodes))
                                  if all(Cardinality(succ[n]) == 2 for n in Nodes))


def LimitedSeq(S):
    return union({functions(range(1, len_ + 1), S) for len_ in range(0, Cardinality(Nodes) + 1)})
