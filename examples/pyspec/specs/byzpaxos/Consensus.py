"""Choosing one value, and choosing it eventually, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/byzpaxos/Consensus.tla
"""

from Naturals import *
from FiniteSets import *

Value = Constant()
chosen = Variable()
vars_ = (chosen,)


def Init():
    return chosen == set()


def Next():
    return chosen == set() and any(chosen_next == {v} for v in Value)


def Spec():
    return Init() and always(step(Next(), vars_))


def TypeOK():
    return chosen.issubset(Value) and IsFiniteSet(chosen)


def Inv():
    return TypeOK() and Cardinality(chosen) <= 1


def LiveSpec():
    return Spec() and WF(vars_, Next())


def Success():
    return eventually(chosen != set())


assume(Value != set())
