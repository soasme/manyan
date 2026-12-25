"""A voucher is issued by a two-phase commit, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/byihive/VoucherIssue.tla
"""

H = Constant()
I = Constant()
V = Constant()

vState = Variable()
vlcState = Variable()
hState = Variable()
iState = Variable()
vtpState = Variable()
vtpIPrepared = Variable()
msgs = Variable()

Messages = (records(type={"Prepared"}, vi=I)
            | records(type={"Prepared"}, vh=H)
            | records(type={"Issue", "Abort"}))


def VTPTypeOK():
    return (vState in functions(V, {"phantom", "valid"})
            and vlcState in functions(V, {"init", "working"})
            and hState in functions(H, {"waiting", "prepared", "holding", "aborted"})
            and iState in functions(I, {"waiting", "prepared", "issued", "aborted"})
            and vtpState in {"init", "done"}
            and vtpIPrepared.issubset(H | I)
            and msgs.issubset(Messages))


def VTPInit():
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and hState == {h: "waiting" for h in H}
            and iState == {i: "waiting" for i in I}
            and vtpState == "init"
            and vtpIPrepared == set()
            and msgs == set())


def VTPRcvPrepared(h, i):
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and vtpState == "init"
            and {"type": "Prepared", "vh": h} in msgs
            and {"type": "Prepared", "vi": i} in msgs
            and vtpIPrepared_next == vtpIPrepared | {h, i}
            and unchanged(vState, vlcState, hState, iState, vtpState, msgs))


def VTPIssue(v):
    return (vState[v] == "phantom"
            and vlcState[v] == "init"
            and vtpState == "init"
            and vtpIPrepared == H | I
            and vtpState_next == "done"
            and vState_next == {**vState, v: "valid"}
            and vlcState_next == {**vlcState, v: "working"}
            and msgs_next == msgs | {{"type": "Issue"}}
            and unchanged(hState, iState, vtpIPrepared))


def VTPAbort(v):
    return (vState[v] == "phantom"
            and vlcState[v] == "init"
            and vtpState == "init"
            and vtpState_next == "done"
            and msgs_next == msgs | {{"type": "Abort"}}
            and unchanged(vState, vlcState, hState, iState, vtpIPrepared))


def HPrepare(h):
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and hState[h] == "waiting"
            and hState_next == {**hState, h: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vh": h}}
            and unchanged(vState, vlcState, vtpState, iState, vtpIPrepared))


def HChooseToAbort(h):
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and hState[h] == "waiting"
            and hState_next == {**hState, h: "aborted"}
            and unchanged(vState, vlcState, vtpState, iState, vtpIPrepared, msgs))


def HRcvIssueMsg(h):
    return (vState in functions(V, {"phantom", "valid"})
            and vlcState in functions(V, {"init", "working"})
            and hState[h] == "waiting"
            and {"type": "Issue"} in msgs
            and hState_next == {**hState, h: "holding"}
            and unchanged(vtpState, vState, vlcState, iState, vtpIPrepared, msgs))


def HRcvAbortMsg(h):
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and hState[h] == "waiting"
            and {"type": "Abort"} in msgs
            and hState_next == {**hState, h: "aborted"}
            and unchanged(vState, vlcState, vtpState, iState, vtpIPrepared, msgs))


def IPrepare(i):
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and iState[i] == "waiting"
            and iState_next == {**iState, i: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vi": i}}
            and unchanged(vState, vlcState, vtpState, hState, vtpIPrepared))


def IChooseToAbort(i):
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and iState[i] == "waiting"
            and iState_next == {**iState, i: "aborted"}
            and unchanged(vState, vlcState, vtpState, hState, vtpIPrepared, msgs))


def IRcvIssueMsg(i):
    return (vState in functions(V, {"phantom", "valid"})
            and vlcState in functions(V, {"init", "working"})
            and iState[i] == "waiting"
            and {"type": "Issue"} in msgs
            and iState_next == {**iState, i: "issued"}
            and unchanged(vtpState, vState, vlcState, hState, vtpIPrepared, msgs))


def IRcvAbortMsg(i):
    return (vState == {v: "phantom" for v in V}
            and vlcState == {v: "init" for v in V}
            and iState[i] == "waiting"
            and {"type": "Abort"} in msgs
            and iState_next == {**iState, i: "aborted"}
            and unchanged(vState, vlcState, vtpState, hState, vtpIPrepared, msgs))


def VTPNext():
    return (any(VTPIssue(v) or VTPAbort(v) for v in V)
            or any(VTPRcvPrepared(h, i) for h in H | I for i in H | I)
            or any(HPrepare(h) or HChooseToAbort(h)
                   or HRcvAbortMsg(h) or HRcvIssueMsg(h)
                   for h in H)
            or any(IPrepare(i) or IChooseToAbort(i)
                   or IRcvAbortMsg(i) or IRcvIssueMsg(i)
                   for i in I))


def VTPConsistent():
    return all(not (hState[h] == "holding" and iState[i] == "aborted")
               and not (hState[h] == "aborted" and iState[i] == "issued")
               for h in H for i in I)


VTPVars = (hState, iState, vState, vlcState, vtpState, vtpIPrepared, msgs)


def VTPSpec():
    return VTPInit() and always(step(VTPNext(), VTPVars))


LifeCycle = instance("VoucherLifeCycle")


def VSpec():
    return LifeCycle.VSpec()
