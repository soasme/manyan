"""The model of the reachability lemmas' test, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MisraReachability/MCReachabilityTest.tla
"""

from ReachabilityTest import *
from Sequences import *

RandomSuccCount = Constant()

RandomSuccSet = SuccSet2(RandomSuccCount)

assume(all(Test[i] for i in domain(Test)))


def LimitedSeq(S):
    return union({functions(range(1, len_ + 1), S) for len_ in range(0, Cardinality(Nodes) + 1)})
