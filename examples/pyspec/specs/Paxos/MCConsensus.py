"""Consensus as an inductive invariant, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Paxos/MCConsensus.tla
"""

from Consensus import *


def ITypeOK():
    return chosen in subsets(Value)


def IInv():
    return ITypeOK() and Cardinality(chosen) <= 1


def ISpec():
    return IInv() and always(step(Next(), chosen))
