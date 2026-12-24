"""The jugs of Die Hard 3: measure 4 gallons with a 3 gallon and a 5 gallon jug.
The invariant says it cannot be done, so the counterexample is the solution."""

from Integers import *

big = Variable()
small = Variable()


def Init():
    return big == 0 and small == 0


def FillBig():
    return big_next == 5 and unchanged(small)


def FillSmall():
    return small_next == 3 and unchanged(big)


def EmptyBig():
    return big_next == 0 and unchanged(small)


def EmptySmall():
    return small_next == 0 and unchanged(big)


def BigToSmall():
    return (big + small <= 3 and big_next == 0 and small_next == big + small
            or big + small > 3 and big_next == big + small - 3 and small_next == 3)


def SmallToBig():
    return (big + small <= 5 and big_next == big + small and small_next == 0
            or big + small > 5 and big_next == 5 and small_next == big + small - 5)


def Next():
    return (FillBig() or FillSmall() or EmptyBig() or EmptySmall()
            or BigToSmall() or SmallToBig())


@invariant
def NotSolved():
    return big != 4
