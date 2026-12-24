"""A channel, as one record.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/AsynchronousInterface/Channel.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

Data = Constant()
chan = Variable()


def TypeInvariant():
    return chan in records(val=Data, rdy={0, 1}, ack={0, 1})


def Init():
    return TypeInvariant() and chan.ack == chan.rdy


def Send(d):
    return chan.rdy == chan.ack and chan_next == {**chan, "val": d, "rdy": 1 - prior}


def Rcv():
    return chan.rdy != chan.ack and chan_next == {**chan, "ack": 1 - prior}


def Next():
    return any(Send(d) for d in Data) or Rcv()


def Spec():
    return Init() and always(step(Next(), chan))
