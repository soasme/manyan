"""The model of the sequentially consistent memory, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/AdvancedExamples/MCInnerSequential.tla
"""

from InnerSequential import *

MaxQLen = Constant()


def Constraint():
    return all(Len(opQ[p]) <= MaxQLen for p in Proc)


def AlwaysResponds():
    return all(leads_to(regFile[p][r].op != "Free", regFile[p][r].op == "Free") for p in Proc for r in Reg)
