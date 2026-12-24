"""What the alternating bit protocol must do.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/TLC/ABCorrectness.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

Data = Constant()
sBit = Variable()
sAck = Variable()
rBit = Variable()
sent = Variable()
rcvd = Variable()


def ABCInit():
    return sBit in {0, 1} and sAck == sBit and rBit == sBit and sent in Data and rcvd in Data


def CSndNewValue(d):
    return sAck == sBit and sent_next == d and sBit_next == 1 - sBit and unchanged(sAck, rBit, rcvd)


def CRcvMsg():
    return rBit != sBit and rBit_next == sBit and rcvd_next == sent and unchanged(sBit, sAck, sent)


def CRcvAck():
    return rBit != sAck and sAck_next == rBit and unchanged(sBit, rBit, sent, rcvd)


def ABCNext():
    return any(CSndNewValue(d) for d in Data) or CRcvMsg() or CRcvAck()


cvars = (sBit, sAck, rBit, sent, rcvd)


def TypeInv():
    return sBit in {0, 1} and sAck in {0, 1} and rBit in {0, 1} and sent in Data and rcvd in Data


def ABCFairness():
    return WF(cvars, CRcvMsg()) and WF(cvars, CRcvAck())


def ABCSpec():
    return ABCInit() and always(step(ABCNext(), cvars)) and ABCFairness()
