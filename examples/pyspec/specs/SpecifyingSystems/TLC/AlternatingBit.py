"""The alternating bit protocol, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/TLC/AlternatingBit.tla
"""

from Naturals import *
from Sequences import *

Data = Constant()
msgQ = Variable()
ackQ = Variable()
sBit = Variable()
sAck = Variable()
rBit = Variable()
sent = Variable()
rcvd = Variable()


def ABInit():
    return (msgQ == ()
            and ackQ == ()
            and sBit in {0, 1}
            and sAck == sBit
            and rBit == sBit
            and sent in Data
            and rcvd in Data)


def ABTypeInv():
    return (msgQ in Seq(product({0, 1}, Data))
            and ackQ in Seq({0, 1})
            and sBit in {0, 1}
            and sAck in {0, 1}
            and rBit in {0, 1}
            and sent in Data
            and rcvd in Data)


def SndNewValue(d):
    return (sAck == sBit
            and sent_next == d
            and sBit_next == 1 - sBit
            and msgQ_next == Append(msgQ, (sBit_next, d))
            and unchanged(ackQ, sAck, rBit, rcvd))


def ReSndMsg():
    return (sAck != sBit
            and msgQ_next == Append(msgQ, (sBit, sent))
            and unchanged(ackQ, sBit, sAck, rBit, sent, rcvd))


def RcvMsg():
    return (msgQ != ()
            and msgQ_next == Tail(msgQ)
            and rBit_next == Head(msgQ)[1]
            and rcvd_next == Head(msgQ)[2]
            and unchanged(ackQ, sBit, sAck, sent))


def SndAck():
    return ackQ_next == Append(ackQ, rBit) and unchanged(msgQ, sBit, sAck, rBit, sent, rcvd)


def RcvAck():
    return (ackQ != ()
            and ackQ_next == Tail(ackQ)
            and sAck_next == Head(ackQ)
            and unchanged(msgQ, sBit, rBit, sent, rcvd))


def Lose(q):
    return (q != ()
            and any(prime(q) == {j: q[j] if j < i else q[j + 1] for j in range(1, Len(q) - 1 + 1)}
                    for i in range(1, Len(q) + 1))
            and unchanged(sBit, sAck, rBit, sent, rcvd))


def LoseMsg():
    return Lose(msgQ) and unchanged(ackQ)


def LoseAck():
    return Lose(ackQ) and unchanged(msgQ)


def ABNext():
    return (any(SndNewValue(d) for d in Data)
            or ReSndMsg() or RcvMsg() or SndAck() or RcvAck()
            or LoseMsg() or LoseAck())


abvars = (msgQ, ackQ, sBit, sAck, rBit, sent, rcvd)


def ABFairness():
    return (WF(abvars, ReSndMsg()) and WF(abvars, SndAck())
            and SF(abvars, RcvMsg()) and SF(abvars, RcvAck()))


def ABSpec():
    return ABInit() and always(step(ABNext(), abvars)) and ABFairness()
