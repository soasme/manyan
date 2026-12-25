"""x + x is even, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/sums_even/sums_even.tla
"""

from Naturals import *


def Even(x):
    return x % 2 == 0


def Odd(x):
    return x % 2 == 1


def T1():
    return all(Even(x + x) for x in Nat)
