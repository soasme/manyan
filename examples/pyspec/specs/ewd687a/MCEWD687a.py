"""The model of EWD687a.py with four processes, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd687a/MCEWD687a.tla
"""

from EWD687a import *

P1 = Constant()
P2 = Constant()
P3 = Constant()
MaxCounter = Constant()

MCProcs = {Leader, P1, P2, P3}

MCEdges = {(Leader, P1), (P1, P2), (P1, P2), (P2, P1), (P2, P3)}


def StateConstraint():
    return all(msgs[e] < MaxCounter and acks[e] < MaxCounter
               and sentUnacked[e] < MaxCounter and rcvdUnacked[e] < MaxCounter
               for e in Edges)
