"""The two-phase handshake, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TwoPhase/TwoPhase.tla
"""

from Naturals import *

XInit = Constant(arity=1)
XAct = Constant(arity=3)

p = Variable()
c = Variable()
x = Variable()


def Init():
    return p == 0 and c == 0 and XInit(x)


def ProducerStep():
    return p == c and XAct(0, x, x_next) and p_next == (p + 1) % 2 and c_next == c


def ConsumerStep():
    return p != c and XAct(1, x, x_next) and c_next == (c + 1) % 2 and p_next == p


def Next():
    return ProducerStep() or ConsumerStep()


def Spec():
    return Init() and always(step(Next(), (p, c, x)))


def Inv():
    return p in {0, 1} and c in {0, 1}


vBar = (p + c) % 2
A = instance("Alternate", v=vBar, x=x, XInit=XInit, XAct=XAct)
