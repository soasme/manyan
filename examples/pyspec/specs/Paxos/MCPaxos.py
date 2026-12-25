"""The model of Paxos, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Paxos/MCPaxos.tla
"""

from Paxos import *
from TLC import Permutations

a1 = Constant()
a2 = Constant()
a3 = Constant()
v1 = Constant()
v2 = Constant()

MCAcceptor = {a1}
MCValue = {v1}
MCQuorum = {{a1}}
MCMaxBallot = 1
MCBallot = range(0, MCMaxBallot + 1)


def MCSymmetry():
    return Permutations(MCAcceptor) | Permutations(MCValue)


def VotingSpecBar():
    return V.Spec()
