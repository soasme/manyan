"""Two-phase commit with a backup transaction manager, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/transaction_commit/2PCwithBTM.tla
"""

from Integers import *

RM = Constant()
RMMAYFAIL = Constant()
TMMAYFAIL = Constant()

rmState = Variable()
tmState = Variable()
pc = Variable()


def canCommit():
    # the original has no bullet here, so \A's scope takes in the \/
    return all(rmState[rmc] in {"prepared"} or any(rmState[rm] in {"committed"} for rm in RM) for rmc in RM)


def canAbort():
    return any(rmState[rm] in {"aborted", "failed"} and not any(rmState[rmc] == "committed" for rmc in RM)
               for rm in RM)


vars_ = (rmState, tmState, pc)

ProcSet = RM | {0} | {10}


def Init():
    return (rmState == {rm: "working" for rm in RM}
            and tmState == "init"
            and pc == {self: case((self in RM, "RS"), (self == 0, "TS"), (self == 10, "BTS")) for self in ProcSet})


def Work(self):
    return ((rmState[self] == "working" and rmState_next == {**rmState, self: "prepared"})
            or ((tmState == "commit" and rmState_next == {**rmState, self: "committed"})
                or ((rmState[self] == "working" or tmState == "abort")
                    and rmState_next == {**rmState, self: "aborted"}))
            or (rmState_next == {**rmState, self: "failed"}
                if RMMAYFAIL and not any(rmState[rm] == "failed" for rm in RM) else
                True and unchanged(rmState)))


def RS(self):
    return (pc[self] == "RS"
            and ((Work(self) and pc_next == {**pc, self: "RS"})
                 if rmState[self] in {"working", "prepared"} else
                 (pc_next == {**pc, self: "Done"} and unchanged(rmState)))
            and unchanged(tmState))


def RManager(self):
    return RS(self)


def TS():
    return (pc[0] == "TS"
            and ((canCommit() and pc_next == {**pc, 0: "TC"})
                 or (canAbort() and pc_next == {**pc, 0: "TA"}))
            and unchanged(rmState, tmState))


def TC():
    return pc[0] == "TC" and tmState_next == "commit" and pc_next == {**pc, 0: "F1"} and unchanged(rmState)


def F1():
    return (pc[0] == "F1"
            and (tmState_next == "hidden" if TMMAYFAIL else True and unchanged(tmState))
            and pc_next == {**pc, 0: "Done"}
            and unchanged(rmState))


def TA():
    return pc[0] == "TA" and tmState_next == "abort" and pc_next == {**pc, 0: "F2"} and unchanged(rmState)


def F2():
    return (pc[0] == "F2"
            and (tmState_next == "hidden" if TMMAYFAIL else True and unchanged(tmState))
            and pc_next == {**pc, 0: "Done"}
            and unchanged(rmState))


def TManager():
    return TS() or TC() or F1() or TA() or F2()


def BTS():
    return (pc[10] == "BTS"
            and ((canCommit() and tmState == "hidden" and pc_next == {**pc, 10: "BTC"})
                 or (canAbort() and tmState == "hidden" and pc_next == {**pc, 10: "BTA"}))
            and unchanged(rmState, tmState))


def BTC():
    return pc[10] == "BTC" and tmState_next == "commit" and pc_next == {**pc, 10: "Done"} and unchanged(rmState)


def BTA():
    return pc[10] == "BTA" and tmState_next == "abort" and pc_next == {**pc, 10: "Done"} and unchanged(rmState)


def BTManager():
    return BTS() or BTC() or BTA()


def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(vars_)


def Next():
    return TManager() or BTManager() or any(RManager(self) for self in RM) or Terminating()


def Spec():
    return (Init() and always(step(Next(), vars_))
            and all(WF(vars_, RManager(self)) for self in RM)
            and WF(vars_, TManager())
            and WF(vars_, BTManager()))


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))


def TypeOK():
    return (rmState in functions(RM, {"working", "prepared", "committed", "aborted", "failed"})
            and tmState in {"init", "commit", "abort", "hidden"})


def Consistency():
    return all(not (rmState[rm1] == "aborted" and rmState[rm2] == "committed") for rm1 in RM for rm2 in RM)


def NotCommitted():
    return all(rmState[rm] != "committed" for rm in RM)
