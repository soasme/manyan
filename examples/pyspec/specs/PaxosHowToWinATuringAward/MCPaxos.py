"""The Toolbox's model of Paxos, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/PaxosHowToWinATuringAward/MCPaxos.tla
"""

from Paxos import *

MaxBallot = Constant()
a1 = Constant()
a2 = Constant()
a3 = Constant()
v1 = Constant()
v2 = Constant()

const_1560336937634605000 = {a1, a2, a3}
const_1560336937634606000 = {v1, v2}
const_1560336937634607000 = {{a1, a2}, {a1, a3}, {a2, a3}}
def_ov_1560336937634609000 = range(0, MaxBallot + 1)
def_ov_1560336937634610000 = range(0, MaxBallot + 1)


def prop_1560336937635612000():
    return V.Spec()
