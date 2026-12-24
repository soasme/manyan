"""A reusable barrier of a lock and two gates, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/barriers/Barriers.tla
"""

from Integers import *
from FiniteSets import *

N = Constant()
assume(N in Nat.difference({0}))

pc = Variable()
lock = Variable()
gate_1 = Variable()
gate_2 = Variable()
rdv = Variable()
vars_ = (pc, lock, gate_1, gate_2, rdv)
ProcSet = range(1, N + 1)


def Init():
    return (lock == 1
            and gate_1 == 0
            and gate_2 == 0
            and rdv == 0
            and pc == {self: "a0" for self in ProcSet})


def a0(self):
    return (pc[self] == "a0"
            and True
            and pc_next == {**pc, self: "a1"}
            and unchanged(lock, gate_1, gate_2, rdv))


def a1(self):
    return (pc[self] == "a1"
            and lock == 1
            and lock_next == 0
            and pc_next == {**pc, self: "a2"}
            and unchanged(gate_1, gate_2, rdv))


def a2(self):
    return (pc[self] == "a2"
            and rdv_next == rdv + 1
            and pc_next == {**pc, self: "a3"}
            and unchanged(lock, gate_1, gate_2))


def a3(self):
    return (pc[self] == "a3"
            and (pc_next == {**pc, self: "a4"} if rdv == N else pc_next == {**pc, self: "a5"})
            and unchanged(lock, gate_1, gate_2, rdv))


def a4(self):
    return (pc[self] == "a4"
            and gate_1_next == gate_1 + N
            and pc_next == {**pc, self: "a5"}
            and unchanged(lock, gate_2, rdv))


def a5(self):
    return (pc[self] == "a5"
            and lock_next == 1
            and pc_next == {**pc, self: "a6"}
            and unchanged(gate_1, gate_2, rdv))


def a6(self):
    return (pc[self] == "a6"
            and gate_1 > 0
            and gate_1_next == gate_1 - 1
            and pc_next == {**pc, self: "a7"}
            and unchanged(lock, gate_2, rdv))


def a7(self):
    return (pc[self] == "a7"
            and lock == 1
            and lock_next == 0
            and pc_next == {**pc, self: "a8"}
            and unchanged(gate_1, gate_2, rdv))


def a8(self):
    return (pc[self] == "a8"
            and rdv_next == rdv - 1
            and pc_next == {**pc, self: "a9"}
            and unchanged(lock, gate_1, gate_2))


def a9(self):
    return (pc[self] == "a9"
            and (pc_next == {**pc, self: "a10"} if rdv == 0 else pc_next == {**pc, self: "a11"})
            and unchanged(lock, gate_1, gate_2, rdv))


def a10(self):
    return (pc[self] == "a10"
            and gate_2_next == gate_2 + N
            and pc_next == {**pc, self: "a11"}
            and unchanged(lock, gate_1, rdv))


def a11(self):
    return (pc[self] == "a11"
            and lock_next == 1
            and pc_next == {**pc, self: "a12"}
            and unchanged(gate_1, gate_2, rdv))


def a12(self):
    return (pc[self] == "a12"
            and gate_2 > 0
            and gate_2_next == gate_2 - 1
            and pc_next == {**pc, self: "a0"}
            and unchanged(lock, gate_1, rdv))


def proc(self):
    return (a0(self)
            or a1(self)
            or a2(self)
            or a3(self)
            or a4(self)
            or a5(self)
            or a6(self)
            or a7(self)
            or a8(self)
            or a9(self)
            or a10(self)
            or a11(self)
            or a12(self))


def Next():
    return any(proc(self) for self in range(1, N + 1))


def Spec():
    return Init() and always(step(Next(), vars_))


def TypeOK():
    return (lock in {0, 1}
            and gate_1 in Nat
            and gate_2 in Nat
            and rdv in Int
            and pc in functions(ProcSet, {"a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "a9", "a10", "a11", "a12"}))


def lockcs(p):
    return pc[p] in {"a2", "a3", "a4", "a5", "a8", "a9", "a10", "a11"}


ProcsInLockCS = {p for p in ProcSet if lockcs(p)}


def LockInv():
    return (all(implies(i != j, not (lockcs(i) and lockcs(j))) for i in ProcSet for j in ProcSet)
            and implies(any(lockcs(p) for p in ProcSet), lock == 0))


def rdvsection(p):
    return pc[p] in {"a3", "a4", "a5", "a6", "a7", "a8"}


ProcsInRdv = {p for p in ProcSet if rdvsection(p)}


def barrier1(p):
    return pc[p] in {"a0", "a1", "a2", "a3", "a4", "a5", "a6"}


ProcsInB1 = {p for p in ProcSet if barrier1(p)}


def barrier2(p):
    return pc[p] in {"a7", "a8", "a9", "a10", "a11", "a12"}


ProcsInB2 = {p for p in ProcSet if barrier2(p)}


def Inv():
    return (gate_1 in range(0, N + 1)
            and gate_2 in range(0, N + 1)
            and rdv == Cardinality(ProcsInRdv)
            and implies(gate_1 > 0, any(pc[p] in {"a5", "a6"} for p in ProcSet))
            and implies(gate_2 > 0, any(pc[p] in {"a11", "a12"} for p in ProcSet))
            and (gate_1 == 0 or gate_2 == 0)
            and implies(any(pc[p] in {"a0", "a1", "a2", "a3", "a4"} for p in ProcSet), not any(pc[p] in {"a7", "a8", "a9", "a10"} for p in ProcSet))
            and implies(any(pc[p] in {"a7", "a8", "a9", "a10"} for p in ProcSet), not any(pc[p] in {"a0", "a1", "a2", "a3", "a4"} for p in ProcSet))
            and gate_1 <= Cardinality(ProcsInB1)
            and implies(any(pc[p] in {"a0", "a1", "a2", "a3", "a4"} for p in ProcSet), gate_1 == 0)
            and all(implies(pc[p] == "a4", rdv == N and all(implies(p != q, pc[q] == "a6") for q in ProcSet)) for p in ProcSet)
            and gate_2 <= Cardinality(ProcsInB2)
            and implies(any(pc[p] in {"a7", "a8", "a9", "a10"} for p in ProcSet), gate_2 == 0)
            and all(implies(pc[p] == "a10", rdv == 0 and all(implies(p != q, pc[q] == "a12") for q in ProcSet)) for p in ProcSet))


def FlushInv():
    return (implies(gate_1 > 0, gate_1 == Cardinality(ProcsInB1))
            and implies(gate_2 > 0, gate_2 == Cardinality(ProcsInB2)))


def pc_translation(self):
    return ("b1" if pc[self] in {"a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "a9", "a10"}
            else ("b0" if pc[self] == "a0" else ("b0" if gate_2 > 0 else "b1")))


B = instance("Barrier", pc={p: pc_translation(p) for p in ProcSet})


def BSpec():
    return B.Spec()
