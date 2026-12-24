"""The model of GermanControl.py, which refines the abstraction, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/GermanProtocol/MCGermanControl.tla
"""

from GermanControl import *
from TLC import Permutations

Other = Constant()
assume(Other not in NODE and Other != NoNode)

Abstract = instance("GermanCMPWithMutex")

Refinement = Abstract.Spec


def Symmetry():
    return Permutations(NODE)
