"""An asynchronous interface.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/AsynchronousInterface/AsynchInterface.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *

Data = Constant()
val = Variable()
rdy = Variable()
ack = Variable()


def TypeInvariant():
    return val in Data and rdy in {0, 1} and ack in {0, 1}


def Init():
    return val in Data and rdy in {0, 1} and ack == rdy


def Send():
    return rdy == ack and val_next in Data and rdy_next == 1 - rdy and unchanged(ack)


def Rcv():
    return rdy != ack and ack_next == 1 - ack and unchanged(val, rdy)


def Next():
    return Send() or Rcv()


def Spec():
    return Init() and always(step(Next(), (val, rdy, ack)))
