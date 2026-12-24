"""The model of GermanCMPWithMutex.py, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/GermanProtocol/MCGermanCMPWithMutex.tla
"""

from GermanCMPWithMutex import *
from TLC import Permutations


def Symmetry():
    return Permutations(NODE)
