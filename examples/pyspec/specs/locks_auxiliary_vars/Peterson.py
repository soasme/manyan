"""Peterson's algorithm, which implements the abstract lock, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/locks_auxiliary_vars/Peterson.tla
"""

from Integers import *


def Other(p):
    return 2 if p == 1 else 1


pc = Variable()
c = Variable()
turn = Variable()
vars_ = (pc, c, turn)

ProcSet = range(1, 3)


def Init():
    return (c == {self: False for self in ProcSet}
            and turn == 1
            and pc == {self: "a0" for self in ProcSet})


def a0(self):
    return pc[self] == "a0" and True and pc_next == {**pc, self: "a1"} and unchanged(c, turn)


def a1(self):
    return pc[self] == "a1" and c_next == {**c, self: True} and pc_next == {**pc, self: "a2"} and turn_next == turn


def a2(self):
    return pc[self] == "a2" and turn_next == Other(self) and pc_next == {**pc, self: "a3"} and c_next == c


def a3(self):
    return (pc[self] == "a3" and (not c[Other(self)] or turn == self)
            and pc_next == {**pc, self: "cs"} and unchanged(c, turn))


def cs(self):
    return pc[self] == "cs" and True and pc_next == {**pc, self: "a4"} and unchanged(c, turn)


def a4(self):
    return pc[self] == "a4" and c_next == {**c, self: False} and pc_next == {**pc, self: "a0"} and turn_next == turn


def proc(self):
    return a0(self) or a1(self) or a2(self) or a3(self) or cs(self) or a4(self)


def Next():
    return any(proc(self) for self in range(1, 3))


def Spec():
    return Init() and always(step(Next(), vars_))


def TypeOK():
    return (c in functions(ProcSet, BOOLEAN)
            and turn in ProcSet
            and pc in functions(ProcSet, {"a0", "a1", "a2", "a3", "cs", "a4"}))


def lockcs(i):
    return pc[i] in {"cs", "a4"}


def Inv():
    return (all(equiv(c[p], pc[p] in {"a2", "a3", "cs", "a4"}) for p in ProcSet)
            and all(implies(pc[p] in {"cs", "a4"}, turn == p or pc[Other(p)] in {"a0", "a1", "a2"}) for p in ProcSet)
            and all(implies(i != j, not (lockcs(i) and lockcs(j))) for i in ProcSet for j in ProcSet))


def pc_translation(label):
    return case((label == "a0", "l0"),
                (label in {"a1", "a2", "a3"}, "l1"),
                (label in {"cs"}, "cs"),
                (label in {"a4"}, "l2"))


lock_translation = 0 if any(pc[p] in {"cs", "a4"} for p in ProcSet) else 1

L = instance("Lock", pc={p: pc_translation(pc[p]) for p in ProcSet}, lock=lock_translation)


def LSpec():
    return L.Spec()
