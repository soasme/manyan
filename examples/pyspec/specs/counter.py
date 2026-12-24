"""A counter that goes round. Fairness makes it reach the top again and again."""

from Integers import *

N = Constant(4)
x = Variable()


def Init():
    return x == 0


def Next():
    return x_next == (x + 1) % N


@invariant
def InRange():
    return x >= 0 and x < N


@temporal
def ReachesTop():
    return always(eventually(x == N - 1))


WF_vars(Next())
