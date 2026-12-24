"""The counter with a lock, which refines `abstract`.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecificationRefinement/good.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *

pc = Variable()
counter = Variable()
tmp = Variable()
lock = Variable()
vars = (pc, counter, tmp, lock)
Threads = range(1, 3)
States = {"start", "inc", "done"}


def Trans(thread, from_, to):
    return pc[thread] == from_ and pc_next == {**pc, thread: to}


def Init():
    return pc == {t: "start" for t in Threads} and counter == 0 and tmp == (0, 0) and lock == 0


def AcquireLock(t):
    return lock == 0 and lock_next == t


def ReleaseLock(t):
    return lock == t and lock_next == 0


def GetCounter(t):
    return tmp_next == {**tmp, t: counter} and unchanged(counter)


def IncCounter(t):
    return counter_next == tmp[t] + 1 and unchanged(tmp)


def Next():
    return any(Trans(t, "start", "inc") and GetCounter(t) and AcquireLock(t)
               or Trans(t, "inc", "done") and IncCounter(t) and ReleaseLock(t)
               for t in Threads)


def Spec():
    return Init() and always(step(Next(), vars))


Mapping = instance("abstract", counter=counter, pc={t: "start" if pc[t] == "inc" else pc[t] for t in Threads})


def Refinement():
    return Mapping.Spec()


BadMapping = instance("bad")


def RefinesBad():
    return BadMapping.Spec()
