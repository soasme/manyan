"""Two threads each add one to a counter, atomically.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecificationRefinement/abstract.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *

pc = Variable()
counter = Variable()
vars = (pc, counter)
Threads = range(1, 3)


def Trans(thread, from_, to):
    return pc[thread] == from_ and pc_next == {**pc, thread: to}


def Init():
    return pc == {t: "start" for t in Threads} and counter == 0


def Next():
    return any(Trans(t, "start", "done") and counter_next == counter + 1 for t in Threads)


def Spec():
    return Init() and always(step(Next(), vars))
