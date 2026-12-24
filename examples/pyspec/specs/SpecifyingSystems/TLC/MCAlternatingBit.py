"""The model of AlternatingBit.py, which implements ABCorrectness.py, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/TLC/MCAlternatingBit.tla
"""

from AlternatingBit import *

instance("ABCorrectness")

msgQLen = Constant()
ackQLen = Constant()


def SeqConstraint():
    return Len(msgQ) <= msgQLen and Len(ackQ) <= ackQLen


def SentLeadsToRcvd():
    return all(leads_to(sent == d and sBit != sAck, rcvd == d) for d in Data)


def ImpliedAction():
    return step(ABCNext(), cvars)


def TNext():
    return WF(msgQ, not prime(ABTypeInv()))


def TProp():
    return all(implies(sent == d, always(sent == d)) for d in Data)


def CSpec():
    return ABSpec() and TNext()
