"""The toolbox's model of Queens.py with four queens, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/N-Queens/Queens.toolbox/FourQueens/MC.tla
"""

from Queens import *
from TLC import *

const_129269484697916000 = 4


def spec_129269484699017000():
    return Spec()


def inv_129269484700018000():
    return TypeInvariant()


def inv_129269484701019000():
    return Invariant()
