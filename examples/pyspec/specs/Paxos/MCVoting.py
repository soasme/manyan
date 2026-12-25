"""The model of the voting algorithm, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Paxos/MCVoting.tla
"""

from Voting import *
from TLC import Permutations

a1 = Constant()
a2 = Constant()
a3 = Constant()
v1 = Constant()
v2 = Constant()

MCAcceptor = {a1, a2, a3}
MCValue = {v1, v2}
MCQuorum = {{a1, a2}, {a1, a3}, {a2, a3}}
MCBallot = range(0, 2)


def MCSymmetry():
    return Permutations(MCAcceptor) | Permutations(MCValue)


def ConsensusSpecBar():
    return C.Spec()
