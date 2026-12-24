"""A voucher is transferred by a two-phase commit, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/byihive/VoucherTransfer.tla
"""

SH = Constant()
DH = Constant()
V = Constant()

vState = Variable()
vlcState = Variable()
shState = Variable()
dhState = Variable()
vtpState = Variable()
vtpTPrepared = Variable()
msgs = Variable()

Messages = (records(type={"Prepared"}, vsh=SH)
            | records(type={"Prepared"}, vdh=DH)
            | records(type={"Transfer", "Abort"}))


def VTPTypeOK():
    return (vState in functions(V, {"valid"})
            and vlcState in functions(V, {"working"})
            and shState in functions(SH, {"holding", "prepared", "transferred", "aborted"})
            and dhState in functions(DH, {"waiting", "prepared", "holding", "aborted"})
            and vtpState in {"init", "done"}
            and vtpTPrepared.issubset(SH | DH)
            and msgs.issubset(Messages))


def VTPInit():
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and shState == {sh: "holding" for sh in SH}
            and dhState == {dh: "waiting" for dh in DH}
            and vtpState == "init"
            and vtpTPrepared == set()
            and msgs == set())


def VTPRcvPrepared(sh, dh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and vtpState == "init"
            and {"type": "Prepared", "vsh": sh} in msgs
            and {"type": "Prepared", "vdh": dh} in msgs
            and vtpTPrepared_next == vtpTPrepared | {sh, dh}
            and unchanged(vState, vlcState, shState, dhState, vtpState, msgs))


def VTPTransfer(v):
    return (vState[v] == "valid"
            and vlcState[v] == "working"
            and vtpState == "init"
            and vtpTPrepared == SH | DH
            and vtpState_next == "done"
            and msgs_next == msgs | {{"type": "Transfer"}}
            and unchanged(shState, dhState, vState, vlcState, vtpTPrepared))


def VTPAbort(v):
    return (vState[v] == "valid"
            and vlcState[v] == "working"
            and vtpState == "init"
            and vtpState_next == "done"
            and msgs_next == msgs | {{"type": "Abort"}}
            and unchanged(vState, vlcState, shState, dhState, vtpTPrepared))


def SHPrepare(sh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and shState[sh] == "holding"
            and shState_next == {**shState, sh: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vsh": sh}}
            and unchanged(vState, vlcState, vtpState, dhState, vtpTPrepared))


def SHChooseToAbort(sh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and shState[sh] == "holding"
            and shState_next == {**shState, sh: "aborted"}
            and unchanged(vState, vlcState, vtpState, dhState, vtpTPrepared, msgs))


def SHRcvTransferMsg(sh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and shState[sh] == "holding"
            and {"type": "Transfer"} in msgs
            and shState_next == {**shState, sh: "transferred"}
            and unchanged(vtpState, vState, vlcState, dhState, vtpTPrepared, msgs))


def SHRcvAbortMsg(sh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and shState[sh] == "holding"
            and {"type": "Abort"} in msgs
            and shState_next == {**shState, sh: "aborted"}
            and unchanged(vState, vlcState, vtpState, dhState, vtpTPrepared, msgs))


def DHPrepare(dh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and dhState[dh] == "waiting"
            and dhState_next == {**dhState, dh: "prepared"}
            and msgs_next == msgs | {{"type": "Prepared", "vdh": dh}}
            and unchanged(vState, vlcState, vtpState, shState, vtpTPrepared))


def DHChooseToAbort(dh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and dhState[dh] == "waiting"
            and dhState_next == {**dhState, dh: "aborted"}
            and unchanged(vState, vlcState, vtpState, shState, vtpTPrepared, msgs))


def DHRcvTransferMsg(dh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and dhState[dh] == "waiting"
            and {"type": "Transfer"} in msgs
            and dhState_next == {**dhState, dh: "holding"}
            and unchanged(vtpState, vState, vlcState, shState, vtpTPrepared, msgs))


def DHRcvAbortMsg(dh):
    return (vState == {v: "valid" for v in V}
            and vlcState == {v: "working" for v in V}
            and dhState[dh] == "waiting"
            and {"type": "Abort"} in msgs
            and dhState_next == {**dhState, dh: "aborted"}
            and unchanged(vState, vlcState, vtpState, shState, vtpTPrepared, msgs))


def VTPNext():
    return (any(VTPTransfer(v) or VTPAbort(v) for v in V)
            or any(VTPRcvPrepared(sh, dh) for sh in SH | DH for dh in SH | DH)
            or any(SHPrepare(sh) or SHChooseToAbort(sh)
                   or SHRcvAbortMsg(sh) or SHRcvTransferMsg(sh)
                   for sh in SH)
            or any(DHPrepare(dh) or DHChooseToAbort(dh)
                   or DHRcvAbortMsg(dh) or DHRcvTransferMsg(dh)
                   for dh in DH))


def VTPConsistent():
    return all(not (shState[sh] == "transferred" and dhState[dh] == "aborted")
               and not (shState[sh] == "aborted" and dhState[dh] == "holding")
               for sh in SH for dh in DH)


VTPVars = (shState, dhState, vState, vlcState, vtpState, vtpTPrepared, msgs)


def VTPSpec():
    return VTPInit() and always(step(VTPNext(), VTPVars))


LifeCycle = instance("VoucherLifeCycle")


def VSpec():
    return LifeCycle.VSpec()
