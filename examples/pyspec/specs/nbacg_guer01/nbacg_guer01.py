"""Non-blocking atomic commitment with a failure detector, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/nbacg_guer01/nbacg_guer01.tla
"""

from Naturals import *
from FiniteSets import *

N = Constant()

nSntNo = Variable()
nSntYes = Variable()
nSntNoF = Variable()
nSntYesF = Variable()
nRcvdYes = Variable()
nRcvdNo = Variable()
someFail = Variable()
pc = Variable()

Proc = range(1, N + 1)
Status = {"YES", "NO", "SENT", "ABORT", "COMMIT", "BYZ"}
vars_ = (nSntNo, nSntYes, nSntYesF, nSntNoF, nRcvdNo, nRcvdYes, someFail, pc)


def Init():
    return (nSntNo == 0 and nSntYes == 0 and nSntNoF == 0 and nSntYesF == 0
            and nRcvdYes == {i: 0 for i in Proc}
            and nRcvdNo == {i: 0 for i in Proc}
            and pc in functions(Proc, {"NO", "YES"})
            and someFail in functions(Proc, BOOLEAN))


def InitYes():
    return (nSntNo == 0 and nSntYes == 0 and nSntNoF == 0 and nSntYesF == 0
            and nRcvdYes == {i: 0 for i in Proc}
            and nRcvdNo == {i: 0 for i in Proc}
            and pc in functions(Proc, {"YES"})
            and someFail in functions(Proc, BOOLEAN))


def InitNo():
    return (nSntNo == 0 and nSntYes == 0 and nSntNoF == 0 and nSntYesF == 0
            and nRcvdYes == {i: 0 for i in Proc}
            and nRcvdNo == {i: 0 for i in Proc}
            and pc in functions(Proc, {"NO"})
            and someFail in functions(Proc, BOOLEAN))


def Crash(i):
    return (pc[i] != "BYZ"
            and pc_next == {**pc, i: "BYZ"}
            and (nSntYesF_next == nSntYesF + 1 if pc[i] == "YES" else nSntYesF_next == nSntYesF)
            and (nSntNoF_next == nSntNoF + 1 if pc[i] == "NO" else nSntNoF_next == nSntNoF)
            and unchanged(nSntNo, nSntYes, nRcvdNo, nRcvdYes, someFail))


def Receive(i):
    return ((pc[i] == "SENT"
             and nRcvdYes[i] < nSntYes + nSntYesF
             and nRcvdYes_next == {**nRcvdYes, i: nRcvdYes[i] + 1}
             and unchanged(nSntYes, nSntNo, nSntYesF, nSntNoF, nRcvdNo, someFail, pc))
            or (pc[i] == "SENT"
                and nRcvdNo[i] < nSntNo + nSntNoF
                and nRcvdNo_next == {**nRcvdNo, i: nRcvdNo[i] + 1}
                and unchanged(nSntYes, nSntNo, nSntYesF, nSntNoF, nRcvdYes, someFail, pc))
            or (pc[i] == "SENT"
                and nRcvdYes[i] == nSntYes + nSntYesF
                and nRcvdNo[i] == nSntNo + nSntNoF
                and unchanged(vars_)))


def SendYes(i):
    return (pc[i] == "YES"
            and someFail[i] == False
            and pc_next == {**pc, i: "SENT"}
            and nSntYes_next == nSntYes + 1
            and unchanged(nSntNo, nSntYesF, nSntNoF, nRcvdNo, nRcvdYes, someFail))


def SendNo(i):
    return (pc[i] == "NO"
            and someFail[i] == False
            and pc_next == {**pc, i: "SENT"}
            and nSntNo_next == nSntNo + 1
            and unchanged(nSntYes, nSntYesF, nSntNoF, nRcvdNo, nRcvdYes, someFail))


def AbortNoYes(i):
    return (someFail[i] == True
            and (pc[i] == "YES" or pc[i] == "NO")
            and pc_next == {**pc, i: "ABORT"}
            and unchanged(nSntNo, nSntYes, nSntYesF, nSntNoF, nRcvdNo, nRcvdYes, someFail))


def AbortSent(i):
    return (pc[i] == "SENT"
            and nRcvdNo[i] > 0
            and pc_next == {**pc, i: "ABORT"}
            and unchanged(nSntNo, nSntYes, nSntYesF, nSntNoF, nRcvdNo, nRcvdYes, someFail))


def Commit(i):
    return (pc[i] == "SENT"
            and nRcvdNo[i] == 0
            and nRcvdYes[i] >= N
            and pc_next == {**pc, i: "COMMIT"}
            and unchanged(nSntNo, nSntYes, nSntYesF, nSntNoF, nRcvdNo, nRcvdYes, someFail))


def Next():
    # True: the original's Next is a conjunction of one item, which is one action, not one per disjunct
    return True and any(Crash(self) or Receive(self) or SendYes(self) or SendNo(self) or AbortNoYes(self)
                        or AbortSent(self) or Commit(self) or unchanged(vars_)
                        for self in Proc)


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, any(Receive(self) or SendYes(self) or SendNo(self) or AbortNoYes(self) or AbortSent(self) or Commit(self) for self in Proc))


def SpecYes():
    return InitYes() and always(step(Next(), vars_)) and WF(vars_, any(Receive(self) or SendYes(self) or SendNo(self) or AbortNoYes(self) or AbortSent(self) or Commit(self) for self in Proc))


def SpecNo():
    return InitNo() and always(step(Next(), vars_)) and WF(vars_, any(Receive(self) or SendYes(self) or SendNo(self) or AbortNoYes(self) or AbortSent(self) or Commit(self) for self in Proc))


def TypeOK():
    return (nSntNo in range(0, N + 1)
            and nSntYes in range(0, N + 1)
            and nSntNoF in range(0, N + 1)
            and nSntYesF in range(0, N + 1)
            and nRcvdYes in functions(Proc, range(0, nSntYes + nSntYesF + 1))
            and nRcvdNo in functions(Proc, range(0, nSntNo + nSntNoF + 1))
            and pc in functions(Proc, Status)
            and someFail in functions(Proc, BOOLEAN))


def AgrrLtl():
    return always(not any(pc[i] == "COMMIT" and pc[j] == "ABORT" for i in Proc for j in Proc))


def AbortValidityLtl():
    return implies(any(pc[i] == "NO" for i in Proc), always(all(pc[i] != "COMMIT" for i in Proc)))


def CommitValidityLtl():
    return implies(all(pc[i] == "YES" and someFail[i] == False for i in Proc),
                   always(all(pc[i] == "BYZ" or pc[i] != "ABORT" for i in Proc)))


def TerminationLtl():
    return implies(always(all(pc[i] != "BYZ" and someFail[i] == False for i in Proc)),
                   eventually(all(pc[i] == "COMMIT" or pc[i] == "ABORT" for i in Proc)))
