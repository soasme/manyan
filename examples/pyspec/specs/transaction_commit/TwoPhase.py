"""Two-phase commit, which implements TCommit.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/transaction_commit/TwoPhase.tla
(MIT, see specs/LICENSE.md)."""

RM = Constant()
rmState = Variable()
tmState = Variable()
tmPrepared = Variable()
msgs = Variable()

Message = records(type={"Prepared"}, rm=RM) | records(type={"Commit", "Abort"})


def TPTypeOK():
    return (rmState in functions(RM, {"working", "prepared", "committed", "aborted"})
            and tmState in {"init", "committed", "aborted"}
            and tmPrepared.issubset(RM)
            and msgs.issubset(Message))


def TPInit():
    return (rmState == {rm: "working" for rm in RM}
            and tmState == "init"
            and tmPrepared == set()
            and msgs == set())


def TMRcvPrepared(rm):
    return (tmState == "init"
            and {"type": "Prepared", "rm": rm} in msgs
            and tmPrepared_next == tmPrepared | {rm}
            and unchanged(rmState, tmState, msgs))


def TMCommit():
    return (tmState == "init"
            and tmPrepared == RM
            and tmState_next == "committed"
            and msgs_next == msgs | {{"type": "Commit"}}
            and unchanged(rmState, tmPrepared))


def TMAbort():
    return (tmState == "init"
            and tmState_next == "aborted"
            and msgs_next == msgs | {{"type": "Abort"}}
            and unchanged(rmState, tmPrepared))


def RMPrepare(rm):
    return (rmState[rm] == "working"
            and rmState_next == {**rmState, rm: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "rm": rm}}
            and unchanged(tmState, tmPrepared))


def RMChooseToAbort(rm):
    return (rmState[rm] == "working"
            and rmState_next == {**rmState, rm: "aborted"}
            and unchanged(tmState, tmPrepared, msgs))


def RMRcvCommitMsg(rm):
    return ({"type": "Commit"} in msgs
            and rmState_next == {**rmState, rm: "committed"}
            and unchanged(tmState, tmPrepared, msgs))


def RMRcvAbortMsg(rm):
    return ({"type": "Abort"} in msgs
            and rmState_next == {**rmState, rm: "aborted"}
            and unchanged(tmState, tmPrepared, msgs))


def TPNext():
    return (TMCommit() or TMAbort()
            or any(TMRcvPrepared(rm) or RMPrepare(rm) or RMChooseToAbort(rm)
                   or RMRcvCommitMsg(rm) or RMRcvAbortMsg(rm)
                   for rm in RM))


def TPSpec():
    return TPInit() and always(step(TPNext(), (rmState, tmState, tmPrepared, msgs)))


TC = instance("TCommit")
