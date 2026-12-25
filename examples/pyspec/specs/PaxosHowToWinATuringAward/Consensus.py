"""Choosing one value, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/PaxosHowToWinATuringAward/Consensus.tla
"""

from Naturals import *
from FiniteSets import *

Value = Constant()
chosen = Variable()


def TypeOK():
    return chosen.issubset(Value) and IsFiniteSet(chosen)


def Init():
    return chosen == set()


def Next():
    return chosen == set() and any(chosen_next == {v} for v in Value)


def Spec():
    return Init() and always(step(Next(), chosen))


def Inv():
    return TypeOK() and Cardinality(chosen) <= 1
