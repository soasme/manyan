"""The toolbox's model of QueensPluscal.py with four queens, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/N-Queens/QueensPluscal.toolbox/FourQueens/MC.tla
"""

from QueensPluscal import *
from TLC import *

const_129269506133433000 = 4


def spec_129269506134534000():
    return LiveSpec()


def inv_129269506135535000():
    return TypeInvariant()


def inv_129269506136536000():
    return Invariant()


def prop_129269506137537000():
    return Termination()
