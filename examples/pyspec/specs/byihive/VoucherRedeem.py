"""A voucher is redeemed by a two-phase commit, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/byihive/VoucherRedeem.tla
"""

H = Constant()
C = Constant()
V = Constant()

vState = Variable()
vlcState = Variable()
hState = Variable()
cState = Variable()
vtpState = Variable()
vtpRPrepared = Variable()
msgs = Variable()

Messages = (records(type={"Prepared"}, vh=H)
            | records(type={"Prepared"}, vc=C)
            | records(type={"Redeem", "Abort"}))


def VTPTypeOK():
    return (vState in functions(V, {"valid", "redeemed"})
            and vlcState in functions(V, {"working", "done"})
            and hState in functions(H, {"holding", "prepared", "redeemed", "aborted"})
            and cState in functions(C, {"waiting", "prepared", "redeemed", "aborted"})
            and vtpState in {"init", "done"}
            and vtpRPrepared.issubset(H | C)
            and msgs.issubset(Messages))


def VTPInit():
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState == {h: "holding" for h in H}
            and cState == {c: "waiting" for c in C}
            and vtpState == "init"
            and vtpRPrepared == set()
            and msgs == set())


def VTPRcvPrepared(h, c):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and vtpState == "init"
            and {"type": "Prepared", "vh": h} in msgs
            and {"type": "Prepared", "vc": c} in msgs
            and vtpRPrepared_next == vtpRPrepared | {h, c}
            and unchanged(vState, vlcState, hState, cState, vtpState, msgs))


def VTPRedeem(v):
    return (vState[v] == "valid"
            and vlcState[v] == "working"
            and vtpState == "init"
            and vtpRPrepared == H | C
            and vtpState_next == "done"
            and vState_next == {**vState, v: "redeemed"}
            and vlcState_next == {**vlcState, v: "done"}
            and msgs_next == msgs | {{"type": "Redeem"}}
            and unchanged(hState, cState, vtpRPrepared))


def VTPAbort(v):
    return (vState[v] == "valid"
            and vlcState[v] == "working"
            and vtpState == "init"
            and vtpState_next == "done"
            and msgs_next == msgs | {{"type": "Abort"}}
            and unchanged(vState, vlcState, hState, cState, vtpRPrepared))


def HPrepare(h):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState[h] == "holding"
            and hState_next == {**hState, h: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vh": h}}
            and unchanged(vState, vlcState, vtpState, cState, vtpRPrepared))


def HChooseToAbort(h):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState[h] == "holding"
            and hState_next == {**hState, h: "aborted"}
            and unchanged(vState, vlcState, vtpState, cState, vtpRPrepared, msgs))


def HRcvRedeemMsg(h):
    return (vState in functions(V, {"valid", "redeemed"})
            and vlcState in functions(V, {"working", "done"})
            and hState[h] == "holding"
            and {"type": "Redeem"} in msgs
            and hState_next == {**hState, h: "redeemed"}
            and unchanged(vtpState, vState, vlcState, cState, vtpRPrepared, msgs))


def HRcvAbortMsg(h):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and hState[h] == "holding"
            and {"type": "Abort"} in msgs
            and hState_next == {**hState, h: "aborted"}
            and unchanged(vState, vlcState, vtpState, cState, vtpRPrepared, msgs))


def CPrepare(c):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and cState[c] == "waiting"
            and cState_next == {**cState, c: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vc": c}}
            and unchanged(vState, vlcState, vtpState, hState, vtpRPrepared))


def CChooseToAbort(c):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and cState[c] == "waiting"
            and cState_next == {**cState, c: "aborted"}
            and unchanged(vState, vlcState, vtpState, hState, vtpRPrepared, msgs))


def CRcvRedeemMsg(c):
    return (vState in functions(V, {"valid", "redeemed"})
            and vlcState in functions(V, {"working", "done"})
            and cState[c] == "waiting"
            and {"type": "Redeem"} in msgs
            and cState_next == {**cState, c: "redeemed"}
            and unchanged(vtpState, vState, vlcState, hState, vtpRPrepared, msgs))


def CRcvAbortMsg(c):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and cState[c] == "waiting"
            and {"type": "Abort"} in msgs
            and cState_next == {**cState, c: "aborted"}
            and unchanged(vState, vlcState, vtpState, hState, vtpRPrepared, msgs))


def VTPNext():
    return (any(VTPRedeem(v) or VTPAbort(v) for v in V)
            or any(VTPRcvPrepared(h, c) for h in H | C for c in H | C)
            or any(HPrepare(h) or HChooseToAbort(h)
                   or HRcvAbortMsg(h) or HRcvRedeemMsg(h)
                   for h in H)
            or any(CPrepare(c) or CChooseToAbort(c)
                   or CRcvAbortMsg(c) or CRcvRedeemMsg(c)
                   for c in C))


def VTPConsistent():
    return all(not (hState[h] == "redeemed" and cState[c] == "aborted")
               and not (hState[h] == "aborted" and cState[c] == "redeemed")
               for h in H for c in C)


VTPVars = (hState, cState, vState, vlcState, vtpState, vtpRPrepared, msgs)


def VTPSpec():
    return VTPInit() and always(step(VTPNext(), VTPVars))


LifeCycle = instance("VoucherLifeCycle")


def VSpec():
    return LifeCycle.VSpec()
