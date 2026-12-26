"""The FLASH protocol with its nodes and data interchangeable, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/FlashProtocol/MCFlashWithMutex.tla
"""

from FlashWithMutex import *
from TLC import *


def Symmetry():
    return Permutations(NODE) | Permutations(DATA)
