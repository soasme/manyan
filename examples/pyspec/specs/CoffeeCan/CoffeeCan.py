"""Beans taken from a can by the colours of two drawn, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/CoffeeCan/CoffeeCan.tla
"""

from Naturals import *

MaxBeanCount = Constant()
assume(MaxBeanCount in Nat and MaxBeanCount >= 1)

can = Variable()

Can = records(black=range(0, MaxBeanCount + 1), white=range(0, MaxBeanCount + 1))


def TypeInvariant():
    return can in Can


def Init():
    return can in {c for c in Can if c.black + c.white in range(1, MaxBeanCount + 1)}


BeanCount = can.black + can.white


def PickSameColorBlack():
    return BeanCount > 1 and can.black >= 2 and can_next == {**can, "black": prior - 1}


def PickSameColorWhite():
    return BeanCount > 1 and can.white >= 2 and can_next == {**can, "black": prior + 1, "white": prior - 2}


def PickDifferentColor():
    return BeanCount > 1 and can.black >= 1 and can.white >= 1 and can_next == {**can, "black": prior - 1}


def Termination():
    return BeanCount == 1 and unchanged(can)


def Next():
    return PickSameColorWhite() or PickSameColorBlack() or PickDifferentColor() or Termination()


def MonotonicDecrease():
    return always(step(prime(BeanCount) < BeanCount, can))


def EventuallyTerminates():
    return eventually(enabled(Termination()))


def LoopInvariant():
    return always(step(equiv(can.white % 2 == 0, can_next.white % 2 == 0), can))


def TerminationHypothesis():
    return (eventually(can.black == 1 and can.white == 0) if can.white % 2 == 0 else
            eventually(can.black == 0 and can.white == 1))


def Spec():
    return Init() and always(step(Next(), can)) and WF(can, Next())
