"""Raynal's non-blocking atomic commitment, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/nbacc_ray97/nbacc_ray97.tla
"""

from Naturals import *
from FiniteSets import *

N = Constant()
assume(N in Nat)

pc = Variable()
rcvd = Variable()
sent = Variable()
fd = Variable()

Proc = range(1, N + 1)
M = {"YES", "NO"}
vars_ = (pc, rcvd, sent, fd)


def Receive(self):
    return any(r.issubset(sent) and rcvd[self].issubset(r) and rcvd_next == {**rcvd, self: r}
               for r in subsets(product(Proc, M)))


def UpdateFailureDetector(self):
    return fd_next == {**fd, self: False} or fd_next == {**fd, self: True}


def UponCrash(self):
    return pc[self] != "CRASH" and pc_next == {**pc, self: "CRASH"} and sent_next == sent


def UponYes(self):
    return pc[self] == "YES" and pc_next == {**pc, self: "SENT"} and sent_next == sent | {(self, "YES")}


def UponNo(self):
    return pc[self] == "NO" and pc_next == {**pc, self: "SENT"} and sent_next == sent | {(self, "NO")}


def UponSent(self):
    return (pc[self] == "SENT"
            and ((fd_next[self] == True and pc_next == {**pc, self: "ABORT"})
                 or (any(msg[2] == "NO" for msg in rcvd[self]) and pc_next == {**pc, self: "ABORT"})
                 or (fd_next[self] == False
                     and {p for p in Proc if any(msg[1] == p and msg[2] == "YES" for msg in rcvd_next[self])} == Proc
                     and pc_next == {**pc, self: "COMMIT"}))
            and sent_next == sent)


def Step(self):
    return (Receive(self)
            and UpdateFailureDetector(self)
            and (UponYes(self) or UponNo(self) or UponCrash(self) or UponSent(self)
                 or (pc_next == pc and sent_next == sent)))


def Init():
    return (sent == set()
            and pc in functions(Proc, {"YES", "NO"})
            and rcvd == {i: set() for i in Proc}
            and fd in functions(Proc, {False, True}))


def InitAllYes():
    return (sent == set()
            and pc == {"Proc": "YES"}
            and rcvd == {i: set() for i in Proc}
            and fd in {i: {True} for i in Proc})


def Next():
    return any(Step(self) for self in Proc)


def Spec():
    return (Init() and always(step(Next(), vars_))
            and WF(vars_, any(Receive(self) and (UponYes(self) or UponNo(self) or UponSent(self)) for self in Proc)))


def TypeOK():
    return (sent.issubset(product(Proc, M))
            and pc in functions(Proc, {"NO", "YES", "ABORT", "COMMIT", "SENT", "CRASH"})
            and rcvd in functions(Proc, subsets(product(Proc, M)))
            and fd in functions(Proc, BOOLEAN))


def Validity():
    return all(pc[i] == "YES" for i in Proc) or all(pc[i] != "COMMIT" for i in Proc)
