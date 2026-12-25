"""Greatest and least element of a set, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dag-consensus/Utils.tla
"""

from Integers import *


def Max(S):
    return choose(x for x in S if all(y <= x for y in S))


def Min(S):
    return choose(x for x in S if all(x <= y for y in S))
