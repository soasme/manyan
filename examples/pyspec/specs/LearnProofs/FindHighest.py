"""The largest value of a sequence, as its PlusCal translation says it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/LearnProofs/FindHighest.tla
"""

from Sequences import *
from Naturals import *
from Integers import *

f = Variable()
h = Variable()
i = Variable()
pc = Variable()


def max_(a, b):
    return a if a >= b else b


vars_ = (f, h, i, pc)


def Init():
    return f in Seq(Nat) and h == -1 and i == 1 and pc == "lb"


def lb():
    return (pc == "lb"
            and ((h_next == max_(h, f[i]) and i_next == i + 1 and pc_next == "lb") if i <= Len(f) else
                 (pc_next == "Done" and unchanged(h, i)))
            and f_next == f)


def Terminating():
    return pc == "Done" and unchanged(f, h, i, pc)


def Next():
    return lb() or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_))


def Termination():
    return eventually(pc == "Done")


def TypeOK():
    return f in Seq(Nat) and i in range(1, Len(f) + 1 + 1) and i in Nat and h in Nat | {-1}


def InductiveInvariant():
    return all(f[idx] <= h for idx in range(1, i - 1 + 1))


def DoneIndexValue():
    return implies(pc == "Done", i == Len(f) + 1)


def Correctness():
    return implies(pc == "Done", all(f[idx] <= h for idx in domain(f)))
