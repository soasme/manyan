"""A FIFO between two channels, with its INSTANCEs written out, as the original has them.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/FIFO/InnerFIFOInstanced.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *
from Sequences import *

Message = Constant()
in_ = Variable()
out = Variable()
q = Variable()


def InChan_TypeInvariant():
    return in_ in records(val=Message, rdy={0, 1}, ack={0, 1})


def InChan_Init():
    return InChan_TypeInvariant() and in_.ack == in_.rdy


def InChan_Send(d):
    return in_.rdy == in_.ack and in__next == {**in_, "val": d, "rdy": 1 - prior}


def InChan_Rcv():
    return in_.rdy != in_.ack and in__next == {**in_, "ack": 1 - prior}


def InChan_Next():
    return any(InChan_Send(d) for d in Message) or InChan_Rcv()


def InChan_Spec():
    return InChan_Init() and always(step(InChan_Next(), in_))


def OutChan_TypeInvariant():
    return out in records(val=Message, rdy={0, 1}, ack={0, 1})


def OutChan_Init():
    return OutChan_TypeInvariant() and out.ack == out.rdy


def OutChan_Send(d):
    return out.rdy == out.ack and out_next == {**out, "val": d, "rdy": 1 - prior}


def OutChan_Rcv():
    return out.rdy != out.ack and out_next == {**out, "ack": 1 - prior}


def OutChan_Next():
    return any(OutChan_Send(d) for d in Message) or OutChan_Rcv()


def OutChan_Spec():
    return OutChan_Init() and always(step(OutChan_Next(), out))


def Init():
    return InChan_Init() and OutChan_Init() and q == ()


def TypeInvariant():
    return InChan_TypeInvariant() and OutChan_TypeInvariant() and q in Seq(Message)


def SSend(msg):
    return InChan_Send(msg) and unchanged(out, q)


def BufRcv():
    return InChan_Rcv() and q_next == Append(q, in_.val) and unchanged(out)


def BufSend():
    return q != () and OutChan_Send(Head(q)) and q_next == Tail(q) and unchanged(in_)


def RRcv():
    return OutChan_Rcv() and unchanged(in_, q)


def Next():
    return any(SSend(msg) for msg in Message) or BufRcv() or BufSend() or RRcv()


def Spec():
    return Init() and always(step(Next(), (in_, out, q)))
