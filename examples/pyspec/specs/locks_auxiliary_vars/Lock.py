"""A lock, as PlusCal translates it.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/locks_auxiliary_vars/Lock.tla
(MIT, see specs/LICENSE.md)."""

from Integers import *

pc = Variable()
lock = Variable()
vars = (pc, lock)
ProcSet = range(1, 3)


def Init():
    return lock == 1 and pc == {self: "l0" for self in ProcSet}


def l0(self):
    return pc[self] == "l0" and True and pc_next == {**pc, self: "l1"} and lock_next == lock


def l1(self):
    return pc[self] == "l1" and lock == 1 and lock_next == 0 and pc_next == {**pc, self: "cs"}


def cs(self):
    return pc[self] == "cs" and True and pc_next == {**pc, self: "l2"} and lock_next == lock


def l2(self):
    return pc[self] == "l2" and lock_next == 1 and pc_next == {**pc, self: "l0"}


def proc(self):
    return l0(self) or l1(self) or cs(self) or l2(self)


def Next():
    return any(proc(self) for self in range(1, 3))


def Spec():
    return Init() and always(step(Next(), vars))


def TypeOK():
    return lock in {0, 1} and pc in functions(ProcSet, {"l0", "l1", "cs", "l2"})


def lockcs(i):
    return pc[i] in {"cs", "l2"}


def LockInv():
    return (all(implies(i != j, not (lockcs(i) and lockcs(j))) for i in ProcSet for j in ProcSet)
            and implies(any(lockcs(p) for p in ProcSet), lock == 0))
