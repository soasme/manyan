"""The jugs of Die Hard 3.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DieHard/DieHard.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

big = Variable()
small = Variable()


def TypeOK():
    return small in range(0, 4) and big in range(0, 6)


def Init():
    return big == 0 and small == 0


def FillSmallJug():
    return small_next == 3 and big_next == big


def FillBigJug():
    return big_next == 5 and small_next == small


def EmptySmallJug():
    return small_next == 0 and big_next == big


def EmptyBigJug():
    return big_next == 0 and small_next == small


def Min(m, n):
    return m if m < n else n


def SmallToBig():
    return big_next == Min(big + small, 5) and small_next == small - (big_next - big)


def BigToSmall():
    return small_next == Min(big + small, 3) and big_next == big - (small_next - small)


def Next():
    return (FillSmallJug() or FillBigJug() or EmptySmallJug() or EmptyBigJug()
            or SmallToBig() or BigToSmall())


def Spec():
    return Init() and always(step(Next(), (big, small)))


def NotSolved():
    return big != 4
