"""The model of Sailfish.py with three nodes, one of them Byzantine, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dag-consensus/TLCSailfish1.tla
"""

from Integers import *
from FiniteSets import *

vs = Variable()
es = Variable()
round_ = Variable()
log = Variable()

n1 = Constant()
n2 = Constant()
n3 = Constant()

N = {n1, n2, n3}
F = {n1}
R = range(1, 5 + 1)


def IsQuorum(Q):
    return Q in {{n1, n3}, {n2, n3}, {n1, n2, n3}}


def IsBlocking(B):
    return B in {{n3}, {n1, n3}, {n2, n3}, {n1, n2, n3}}


LeaderSchedule = (n1, n2, n3)


def Leader(r):
    return LeaderSchedule[((r - 1) % Cardinality(N)) + 1]


GST = 3

instance("Sailfish")


def StateConstraint():
    return all(round_[n] in range(0, Max(R) + 1) for n in N.difference(F))


def Done():
    return all(round_[n] == Max(R) for n in N.difference(F))


def Terminate():
    return Done() and unchanged(vs, es, round_, log)


def TerminatingSpec():
    return Init() and always(step(Next() or Terminate(), (vs, es, round_, log)))
