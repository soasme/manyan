"""The model of the German protocol with data, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/GermanProtocol/MCGermanData.tla
"""

from GermanData import *
from TLC import Permutations


def Symmetry():
    return Permutations(NODE) | Permutations(DATA)
