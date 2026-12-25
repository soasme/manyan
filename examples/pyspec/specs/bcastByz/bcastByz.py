"""Broadcast with Byzantine faults, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/bcastByz/bcastByz.tla
"""

from Naturals import *
from FiniteSets import *

N = Constant()
T = Constant()
F = Constant()

Corr = Variable()
Faulty = Variable()
pc = Variable()
rcvd = Variable()
sent = Variable()

assume(N in Nat and T in Nat and F in Nat and N > 3 * T and T >= F and F >= 0)

Proc = range(1, N + 1)
M = {"ECHO"}
ByzMsgs = product(Faulty, M)
vars_ = (pc, rcvd, sent, Corr, Faulty)


def Init():
    return (sent == set()
            and pc in functions(Proc, {"V0", "V1"})
            and rcvd == {i: set() for i in Proc}
            and Corr in subsets(Proc)
            and Cardinality(Corr) == N - F
            and Faulty == Proc.difference(Corr))


def InitNoBcast():
    return pc in functions(Proc, {"V0"}) and Init()


def Receive(self, includeByz):
    return any(rcvd_next == {i: rcvd[i] if i != self else rcvd[self] | newMessages for i in Proc}
               for newMessages in subsets(sent | (ByzMsgs if includeByz else set())))


def ReceiveFromCorrectSender(self):
    return Receive(self, False)


def ReceiveFromAnySender(self):
    return Receive(self, True)


def UponV1(self):
    return (pc[self] == "V1"
            and pc_next == {**pc, self: "SE"}
            and sent_next == sent | {(self, "ECHO")}
            and unchanged(Corr, Faulty))


def UponNonFaulty(self):
    return (pc[self] in {"V0", "V1"}
            and Cardinality(rcvd_next[self]) >= N - 2 * T
            and Cardinality(rcvd_next[self]) < N - T
            and pc_next == {**pc, self: "SE"}
            and sent_next == sent | {(self, "ECHO")}
            and unchanged(Corr, Faulty))


def UponAcceptNotSentBefore(self):
    return (pc[self] in {"V0", "V1"}
            and Cardinality(rcvd_next[self]) >= N - T
            and pc_next == {**pc, self: "AC"}
            and sent_next == sent | {(self, "ECHO")}
            and unchanged(Corr, Faulty))


def UponAcceptSentBefore(self):
    return (pc[self] == "SE"
            and Cardinality(rcvd_next[self]) >= N - T
            and pc_next == {**pc, self: "AC"}
            and sent_next == sent
            and unchanged(Corr, Faulty))


def Step(self):
    return (ReceiveFromAnySender(self)
            and (UponV1(self) or UponNonFaulty(self) or UponAcceptNotSentBefore(self) or UponAcceptSentBefore(self)))


def Next():
    return any(Step(self) for self in Corr) or unchanged(vars_)


def Spec():
    return (Init() and always(step(Next(), vars_))
            and WF(vars_, any(ReceiveFromCorrectSender(self)
                              and (UponV1(self) or UponNonFaulty(self) or UponAcceptNotSentBefore(self)
                                   or UponAcceptSentBefore(self))
                              for self in Corr)))


def SpecNoBcast():
    return InitNoBcast() and always(step(Next(), vars_))


def TypeOK():
    return (pc in functions(Proc, {"V0", "V1", "SE", "AC"})
            and Corr.issubset(Proc)
            and Faulty.issubset(Proc)
            and sent.issubset(product(Proc, M))
            and rcvd in functions(Proc, subsets(sent | ByzMsgs)))


def FCConstraints():
    return (Corr.issubset(Proc)
            and Faulty.issubset(Proc)
            and IsFiniteSet(Corr)
            and IsFiniteSet(Faulty)
            and Corr | Faulty == Proc
            and Faulty == Proc.difference(Corr)
            and Cardinality(Corr) >= N - T
            and Cardinality(Faulty) <= T
            and ByzMsgs.issubset(product(Proc, M))
            and IsFiniteSet(ByzMsgs)
            and Cardinality(ByzMsgs) == Cardinality(Faulty))


def CorrLtl():
    return implies(all(pc[i] == "V1" for i in Corr), eventually(all(pc[i] == "AC" for i in Corr)))


def RelayLtl():
    return always(implies(any(pc[i] == "AC" for i in Corr), eventually(all(pc[i] == "AC" for i in Corr))))


def UnforgLtl():
    return implies(all(pc[i] == "V0" for i in Corr), always(all(pc[i] != "AC" for i in Corr)))


def Unforg():
    return all(implies(i in Corr, pc[i] != "AC") for i in Proc)
