"""The model of ACP_NB.py, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/acp/ACP_NB_TLC.tla
"""

from ACP_NB import *
from TLC import Permutations


def Perms():
    return Permutations(participants)


def AC4_alt():
    return always(step(all(implies(participant[i].decision == commit, participant_next[i].decision == commit)
                           for i in participants)
                       and all(implies(participant[j].decision == abort, participant_next[j].decision == abort)
                               for j in participants),
                       (participant,)))
