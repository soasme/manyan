"""A voucher is cancelled by a two-phase commit, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/byihive/VoucherCancel.tla
"""

H = Constant()
I = Constant()
V = Constant()

vState = Variable()
vlcState = Variable()
hState = Variable()
iState = Variable()
vtpState = Variable()
vtpCPrepared = Variable()
msgs = Variable()

Messages = (records(type={"Prepared"}, vh=H)
            | records(type={"Prepared"}, vi=I)
            | records(type={"Cancel", "Abort"}))


def VTPTypeOK():
    return (vState in functions(V, {"valid", "cancelled"})
            and vlcState in functions(V, {"working", "done"})
            and hState in functions(H, {"holding", "prepared", "cancelled", "aborted"})
            and iState in functions(I, {"waiting", "prepared", "cancelled", "aborted"})
            and vtpState in {"init", "done"}
            and vtpCPrepared.issubset(H | I)
            and msgs.issubset(Messages))


def VTPInit():
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState == {h: "holding" for h in H}
            and iState == {i: "waiting" for i in I}
            and vtpState == "init"
            and vtpCPrepared == set()
            and msgs == set())


def VTPRcvPrepared(h, i):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and vtpState == "init"
            and {"type": "Prepared", "vh": h} in msgs
            and {"type": "Prepared", "vi": i} in msgs
            and vtpCPrepared_next == vtpCPrepared | {h, i}
            and unchanged(vState, vlcState, hState, iState, vtpState, msgs))


def VTPCancel(v):
    return (vState[v] == "valid"
            and vlcState[v] == "working"
            and vtpState == "init"
            and vtpCPrepared == H | I
            and vtpState_next == "done"
            and vState_next == {**vState, v: "cancelled"}
            and vlcState_next == {**vlcState, v: "done"}
            and msgs_next == msgs | {{"type": "Cancel"}}
            and unchanged(hState, iState, vtpCPrepared))


def VTPAbort(v):
    return (vState[v] == "valid"
            and vlcState[v] == "working"
            and vtpState == "init"
            and vtpState_next == "done"
            and msgs_next == msgs | {{"type": "Abort"}}
            and unchanged(vState, vlcState, hState, iState, vtpCPrepared))


def HPrepare(h):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState[h] == "holding"
            and hState_next == {**hState, h: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vh": h}}
            and unchanged(vState, vlcState, vtpState, iState, vtpCPrepared))


def HChooseToAbort(h):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState[h] == "holding"
            and hState_next == {**hState, h: "aborted"}
            and unchanged(vState, vlcState, vtpState, iState, vtpCPrepared, msgs))


def HRcvCancelMsg(h):
    return (vState in functions(V, {"valid", "cancelled"})
            and vlcState in functions(V, {"working", "done"})
            and hState[h] == "holding"
            and {"type": "Cancel"} in msgs
            and hState_next == {**hState, h: "cancelled"}
            and unchanged(vtpState, vState, vlcState, iState, vtpCPrepared, msgs))


def HRcvAbortMsg(h):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState[h] == "holding"
            and {"type": "Abort"} in msgs
            and hState_next == {**hState, h: "aborted"}
            and unchanged(vState, vlcState, vtpState, iState, vtpCPrepared, msgs))


def IPrepare(i):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and iState[i] == "waiting"
            and iState_next == {**iState, i: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vi": i}}
            and unchanged(vState, vlcState, vtpState, hState, vtpCPrepared))


def IChooseToAbort(i):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and iState[i] == "waiting"
            and iState_next == {**iState, i: "aborted"}
            and unchanged(vState, vlcState, vtpState, hState, vtpCPrepared, msgs))


def IRcvCancelMsg(i):
    return (vState in functions(V, {"valid", "cancelled"})
            and vlcState in functions(V, {"working", "done"})
            and iState[i] == "waiting"
            and {"type": "Cancel"} in msgs
            and iState_next == {**iState, i: "cancelled"}
            and unchanged(vtpState, vState, vlcState, hState, vtpCPrepared, msgs))


def IRcvAbortMsg(i):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and iState[i] == "waiting"
            and {"type": "Abort"} in msgs
            and iState_next == {**iState, i: "aborted"}
            and unchanged(vState, vlcState, vtpState, hState, vtpCPrepared, msgs))


def VTPNext():
    return (any(VTPCancel(v) or VTPAbort(v) for v in V)
            or any(VTPRcvPrepared(h, i) for h in H | I for i in H | I)
            or any(HPrepare(h) or HChooseToAbort(h)
                   or HRcvAbortMsg(h) or HRcvCancelMsg(h)
                   for h in H)
            or any(IPrepare(i) or IChooseToAbort(i)
                   or IRcvAbortMsg(i) or IRcvCancelMsg(i)
                   for i in I))


def VTPConsistent():
    return all(not (hState[h] == "cancelled" and iState[i] == "aborted")
               and not (hState[h] == "aborted" and iState[i] == "cancelled")
               for h in H for i in I)


VTPVars = (hState, iState, vState, vlcState, vtpState, vtpCPrepared, msgs)


def VTPSpec():
    return VTPInit() and always(step(VTPNext(), VTPVars))


LifeCycle = instance("VoucherLifeCycle")


def VSpec():
    return LifeCycle.VSpec()
