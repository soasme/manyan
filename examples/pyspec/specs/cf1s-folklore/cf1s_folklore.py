"""One-step Byzantine consensus, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/cf1s-folklore/cf1s_folklore.tla
"""

from Naturals import *
from FiniteSets import *

N = Constant()
T = Constant()
F = Constant()

nSnt0 = Variable()
nSnt1 = Variable()
nSnt0F = Variable()
nSnt1F = Variable()
nFaulty = Variable()
pc = Variable()
nRcvd0 = Variable()
nRcvd1 = Variable()

assume(N in Nat and T in Nat and F in Nat and N > 3 * T and T >= F and F >= 0)

Proc = range(1, N + 1)
Status = {"V0", "V1", "S0", "S1", "D0", "D1", "U0", "U1", "BYZ"}
vars_ = (nSnt0, nSnt1, nSnt0F, nSnt1F, nFaulty, pc, nRcvd0, nRcvd1)


def Init():
    return (pc in functions(Proc, {"V0", "V1"})
            and nSnt0 == 0 and nSnt1 == 0 and nSnt0F == 0 and nSnt1F == 0 and nFaulty == 0
            and nRcvd0 == {i: 0 for i in Proc}
            and nRcvd1 == {i: 0 for i in Proc})


def Faulty(i):
    return (nFaulty < F
            and pc[i] != "BYZ"
            and pc_next == {**pc, i: "BYZ"}
            and nFaulty_next == nFaulty + 1
            and (nSnt0F_next == nSnt0F + 1 if pc[i] == "V0" else nSnt0F_next == nSnt0F)
            and (nSnt0F_next == nSnt1F + 1 if pc[i] == "V1" else nSnt1F_next == nSnt1F)
            and unchanged(nSnt0, nSnt1, nRcvd0, nRcvd1))


def Propose(i):
    return ((pc[i] == "V0"
             and pc_next == {**pc, i: "S0"}
             and nSnt0_next == nSnt0 + 1
             and unchanged(nSnt1, nSnt0F, nSnt1F, nFaulty, nRcvd0, nRcvd1))
            or (pc[i] == "V1"
                and pc_next == {**pc, i: "S1"}
                and nSnt1_next == nSnt1 + 1
                and unchanged(nSnt0, nSnt0F, nSnt1F, nFaulty, nRcvd0, nRcvd1)))


def Receive(i):
    return ((nRcvd0[i] < nSnt0 + nSnt0F
             and nRcvd0_next == {**nRcvd0, i: nRcvd0[i] + 1}
             and unchanged(nSnt0, nSnt1, nSnt0F, nFaulty, pc, nSnt1F, nRcvd1))
            or (nRcvd1[i] < nSnt1 + nSnt1F
                and nRcvd1_next == {**nRcvd1, i: nRcvd1[i] + 1}
                and unchanged(nSnt0, nSnt1, nSnt0F, nFaulty, pc, nSnt1F, nRcvd0))
            or (nRcvd0[i] == nSnt0
                and nRcvd1[i] == nSnt1
                and unchanged(vars_)))


def Decide(i):
    return ((pc[i] == "S0" or pc[i] == "S1")
            and nRcvd0[i] + nRcvd1[i] >= N - T
            and ((nRcvd0[i] >= N - T and pc_next == {**pc, i: "D0"})
                 or (nRcvd1[i] >= N - T and pc_next == {**pc, i: "D1"})
                 or (nRcvd0[i] < N - T and nRcvd1[i] < N - T and pc[i] == "S0" and pc_next == {**pc, i: "U0"})
                 or (nRcvd0[i] < N - T and nRcvd1[i] < N - T and pc[i] == "S1" and pc_next == {**pc, i: "U1"}))
            and unchanged(nSnt0, nSnt1, nSnt0F, nSnt1F, nFaulty, nRcvd0, nRcvd1))


def Next():
    # True: the original's Next is a conjunction of one item, which is one action, not one per disjunct
    return True and any(Receive(self) or Propose(self) or Decide(self) or Faulty(self) or unchanged(vars_)
                        for self in Proc)


def Spec():
    return (Init() and always(step(Next(), vars_))
            and WF(vars_, any(Receive(self) or Propose(self) or Decide(self) for self in Proc)))


def Init0():
    return (pc == {i: "V0" for i in Proc}
            and nSnt0 == 0 and nSnt1 == 0 and nSnt0F == 0 and nSnt1F == 0 and nFaulty == 0
            and nRcvd0 == {i: 0 for i in Proc}
            and nRcvd1 == {i: 0 for i in Proc})


def Init1():
    return (pc == {i: "V1" for i in Proc}
            and nSnt0 == 0 and nSnt1 == 0 and nSnt0F == 0 and nSnt1F == 0 and nFaulty == 0
            and nRcvd0 == {i: 0 for i in Proc}
            and nRcvd1 == {i: 0 for i in Proc})


def TypeOK():
    return (pc in functions(Proc, Status)
            and nSnt0 in range(0, N + 1)
            and nSnt1 in range(0, N + 1)
            and nSnt0F in range(0, N + 1)
            and nSnt1F in range(0, N + 1)
            and nFaulty in range(0, F + 1)
            and nRcvd0 in functions(Proc, range(0, N + 1))
            and nRcvd1 in functions(Proc, range(0, N + 1)))


def OneStep0_Ltl():
    return implies(all(pc[i] == "V0" for i in Proc),
                   always(all(pc[i] != "U0" and pc[i] != "U1" and pc[i] != "D1" for i in Proc)))


def OneStep1_Ltl():
    return implies(all(pc[i] == "V1" for i in Proc),
                   eventually(all(pc[i] != "U0" and pc[i] != "U1" and pc[i] != "D0" for i in Proc)))
