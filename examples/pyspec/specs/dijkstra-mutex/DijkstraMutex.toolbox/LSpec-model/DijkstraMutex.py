"""Dijkstra's mutual exclusion, as PlusCal translates it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/dijkstra-mutex/DijkstraMutex.toolbox/LSpec-model/DijkstraMutex.tla
"""

from Integers import *

Proc = Constant()
defaultInitValue = Constant()

b = Variable()
c = Variable()
k = Variable()
pc = Variable()
temp = Variable()
vars_ = (b, c, k, pc, temp)
ProcSet = Proc


def Init():
    return (b == {i: True for i in Proc}
            and c == {i: True for i in Proc}
            and k in Proc
            and temp == {self: defaultInitValue for self in Proc}
            and pc == {self: "Li0" for self in ProcSet})


def Li0(self):
    return (pc[self] == "Li0"
            and b_next == {**b, self: False}
            and pc_next == {**pc, self: "Li1"}
            and unchanged(c, k, temp))


def Li1(self):
    return (pc[self] == "Li1"
            and (pc_next == {**pc, self: "Li2"} if k != self else pc_next == {**pc, self: "Li4a"})
            and unchanged(b, c, k, temp))


def Li2(self):
    return (pc[self] == "Li2"
            and c_next == {**c, self: True}
            and pc_next == {**pc, self: "Li3a"}
            and unchanged(b, k, temp))


def Li3a(self):
    return (pc[self] == "Li3a"
            and temp_next == {**temp, self: k}
            and pc_next == {**pc, self: "Li3b"}
            and unchanged(b, c, k))


def Li3b(self):
    return (pc[self] == "Li3b"
            and (pc_next == {**pc, self: "Li3c"} if b[temp[self]] else pc_next == {**pc, self: "Li3d"})
            and unchanged(b, c, k, temp))


def Li3c(self):
    return (pc[self] == "Li3c"
            and k_next == self
            and pc_next == {**pc, self: "Li3d"}
            and unchanged(b, c, temp))


def Li3d(self):
    return (pc[self] == "Li3d"
            and pc_next == {**pc, self: "Li1"}
            and unchanged(b, c, k, temp))


def Li4a(self):
    return (pc[self] == "Li4a"
            and c_next == {**c, self: False}
            and temp_next == {**temp, self: Proc.difference({self})}
            and pc_next == {**pc, self: "Li4b"}
            and unchanged(b, k))


def Li4b(self):
    return (pc[self] == "Li4b"
            and (any(temp_next == {**temp, self: temp[self].difference({j})}
                     and (pc_next == {**pc, self: "Li1"} if not c[j] else pc_next == {**pc, self: "Li4b"})
                     for j in temp[self])
                 if temp[self] != set() else
                 pc_next == {**pc, self: "cs"} and temp_next == temp)
            and unchanged(b, c, k))


def cs(self):
    return (pc[self] == "cs"
            and True
            and pc_next == {**pc, self: "Li5"}
            and unchanged(b, c, k, temp))


def Li5(self):
    return (pc[self] == "Li5"
            and c_next == {**c, self: True}
            and pc_next == {**pc, self: "Li6"}
            and unchanged(b, k, temp))


def Li6(self):
    return (pc[self] == "Li6"
            and b_next == {**b, self: True}
            and pc_next == {**pc, self: "ncs"}
            and unchanged(c, k, temp))


def ncs(self):
    return (pc[self] == "ncs"
            and True
            and pc_next == {**pc, self: "Li0"}
            and unchanged(b, c, k, temp))


def P(self):
    return (Li0(self)
            or Li1(self)
            or Li2(self)
            or Li3a(self)
            or Li3b(self)
            or Li3c(self)
            or Li3d(self)
            or Li4a(self)
            or Li4b(self)
            or cs(self)
            or Li5(self)
            or Li6(self)
            or ncs(self))


def Next():
    return any(P(self) for self in Proc)


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, P(self)) for self in Proc)


def MutualExclusion():
    return all(implies(i != j, not (pc[i] == "cs" and pc[j] == "cs")) for i in Proc for j in Proc)


def DeadlockFree():
    return all(leads_to(pc[i] == "Li0", any(pc[j] == "cs" for j in Proc)) for i in Proc)


def StarvationFree():
    return all(leads_to(pc[i] == "Li0", pc[i] == "cs") for i in Proc)


def LSpec():
    return (Init() and always(step(Next(), vars_))
            and all(WF(vars_, pc[self] != "ncs" and P(self)) for self in Proc))


def DeadlockFreedom():
    return all(leads_to(pc[i] not in {"Li5", "Li6", "ncs"}, any(pc[j] == "cs" for j in Proc)) for i in Proc)
