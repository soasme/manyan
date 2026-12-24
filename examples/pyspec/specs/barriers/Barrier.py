"""A barrier: no process goes on until all have arrived.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/barriers/Barrier.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *

N = Constant()
pc = Variable()
vars = (pc,)
ProcSet = range(1, N + 1)


def Init():
    return pc == {p: "b0" for p in ProcSet}


def b0(self):
    return pc[self] == "b0" and pc_next == {**pc, self: "b1"}


def b1():
    return all(pc[p] == "b1" for p in ProcSet) and pc_next == {p: "b0" for p in ProcSet}


def Next():
    return any(b0(p) for p in ProcSet) or b1()


def Spec():
    return Init() and always(step(Next(), vars))


def TypeOK():
    return pc in functions(ProcSet, {"b0", "b1"})


def BarrierProperty():
    return always(step(all(implies(pc[p] == "b0" and pc[q] == "b1", pc_next[q] == "b1")
                           for p in ProcSet for q in ProcSet), vars))
