"""The model of TCP for two peers, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/tcp/MCtcp.tla
"""

from TLC import *
from tcp import *

A = Constant()
B = Constant()
peers = {A, B}


def Symmetry():
    return Permutations(peers)


def MCInit():
    return any(tcb == {p: True for p in Peers}
               and connstate == {p: "SYN-SENT" if p == node else "LISTEN" for p in Peers}
               and network == {p: () if p == node else ("SYN",) for p in Peers}
               for node in Peers)


def NoRetransmission():
    return all(network[p][i] != network[p][i + 1] for p in Peers for i in range(1, Len(network[p]) - 1 + 1))


def SingleActiveOpen():
    return not any(ACTIVE_OPEN(local, remote) or PASSIVE_OPEN(local, remote) or SEND(local, remote)
                   for local in Peers for remote in Peers)
