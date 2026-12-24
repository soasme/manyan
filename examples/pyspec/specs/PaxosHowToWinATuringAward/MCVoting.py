"""The Toolbox's model of the voting algorithm, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/PaxosHowToWinATuringAward/MCVoting.tla
"""

from Voting import *

a1 = Constant()
a2 = Constant()
a3 = Constant()
v1 = Constant()
v2 = Constant()

const_156180051387243000 = {a1, a2, a3}
const_156180051387244000 = {v1, v2}
const_156180051387245000 = {{a1, a2}, {a1, a3}, {a2, a3}}
def_ov_156180051387246000 = range(0, 3)


def prop_156180051387248000():
    return C.Spec()
