"""Readers and writers served in order by a queue, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ReadersWriters/ReadersWriters.tla
"""

from FiniteSets import *
from Naturals import *
from Sequences import *

NumActors = Constant()

readers = Variable()  # the processes now reading
writers = Variable()  # the processes now writing
waiting = Variable()  # the queue of processes waiting for the resource

vars_ = (readers, writers, waiting)

Actors = range(1, NumActors + 1)


def ToSet(s):
    return {s[i] for i in domain(s)}


def read(s):
    return s[1] == "read"


def write(s):
    return s[1] == "write"


WaitingToRead = {p[2] for p in ToSet(SelectSeq(waiting, read))}

WaitingToWrite = {p[2] for p in ToSet(SelectSeq(waiting, write))}


def TryRead(actor):
    return (actor not in WaitingToRead
            and waiting_next == Append(waiting, ("read", actor))
            and unchanged(readers, writers))


def TryWrite(actor):
    return (actor not in WaitingToWrite
            and waiting_next == Append(waiting, ("write", actor))
            and unchanged(readers, writers))


def Read(actor):
    return (readers_next == readers | {actor}
            and waiting_next == Tail(waiting)
            and unchanged(writers))


def Write(actor):
    return (readers == set()
            and writers_next == writers | {actor}
            and waiting_next == Tail(waiting)
            and unchanged(readers))


def ReadOrWrite():
    pair = Head(waiting)
    actor = pair[2]
    return (waiting != ()
            and writers == set()
            and case((pair[1] == "read", Read(actor)), (pair[1] == "write", Write(actor))))


def StopActivity(actor):
    return ((readers_next == readers.difference({actor}) and unchanged(writers, waiting))
            if actor in readers else
            (writers_next == writers.difference({actor}) and unchanged(readers, waiting)))


def Stop():
    return any(StopActivity(actor) for actor in readers | writers)


def Init():
    return readers == set() and writers == set() and waiting == ()


def Next():
    return (any(TryRead(actor) for actor in Actors)
            or any(TryWrite(actor) for actor in Actors)
            or ReadOrWrite()
            or Stop())


def Fairness():
    return (all(WF(vars_, TryRead(actor)) for actor in Actors)
            and all(WF(vars_, TryWrite(actor)) for actor in Actors)
            and WF(vars_, ReadOrWrite())
            and WF(vars_, Stop()))


def Spec():
    return Init() and always(step(Next(), vars_)) and Fairness()


def TypeOK():
    return (readers.issubset(Actors)
            and writers.issubset(Actors)
            and waiting in Seq(product({"read", "write"}, Actors)))


def Safety():
    return (not (readers != set() and writers != set())
            and Cardinality(writers) <= 1)


def Liveness():
    return (all(always(eventually(actor in readers)) for actor in Actors)
            and all(always(eventually(actor in writers)) for actor in Actors)
            and all(always(eventually(actor not in readers)) for actor in Actors)
            and all(always(eventually(actor not in writers)) for actor in Actors))
