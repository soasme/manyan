"""Two steps that alternate, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/TwoPhase/Alternate.tla
"""

from Naturals import *

v = Variable()
x = Variable()
XInit = Constant(arity=1)
XAct = Constant(arity=3)


def Init():
    return v == 0 and XInit(x)


def Next():
    return v_next == (v + 1) % 2 and XAct(v, x, x_next)


def Spec():
    return Init() and always(step(Next(), (v, x)))
