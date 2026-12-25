"""Bitwise and, of naturals, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/tower_of_hanoi/Hanoi.toolbox/Model_1/Bits.tla
"""

from Integers import *


def And(x, y, n, m):
    exp = 2 ** n
    return 0 if m == 0 else exp * ((x // exp) % 2) * ((y // exp) % 2) + And(x, y, n + 1, m // 2)


# x & y of the original
def BitAnd(x, y):
    return And(x, y, 0, x)
