"""A voucher is issued, then redeemed or cancelled.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/byihive/VoucherLifeCycle.tla
(MIT, see specs/LICENSE.md)."""

V = Constant()
vState = Variable()
vlcState = Variable()


def VTypeOK():
    return (vState in functions(V, {"phantom", "valid", "redeemed", "cancelled"})
            and vlcState in functions(V, {"init", "working", "done"}))


def VInit():
    return vState == {v: "phantom" for v in V} and vlcState == {v: "init" for v in V}


def Issue(v):
    return (vState[v] == "phantom" and vlcState[v] == "init"
            and vState_next == {**vState, v: "valid"}
            and vlcState_next == {**vlcState, v: "working"})


def Transfer(v):
    return vState[v] == "valid" and unchanged(vState, vlcState)


def Redeem(v):
    return (vState[v] == "valid" and vlcState[v] == "working"
            and vState_next == {**vState, v: "redeemed"}
            and vlcState_next == {**vlcState, v: "done"})


def Cancel(v):
    return (vState[v] == "valid" and vlcState[v] == "working"
            and vState_next == {**vState, v: "cancelled"}
            and vlcState_next == {**vlcState, v: "done"})


def VNext():
    return any(Issue(v) or Redeem(v) or Transfer(v) or Cancel(v) for v in V)


def VConsistent():
    return all(vlcState[v] == "done" and vState[v] in {"redeemed", "cancelled"}
               or vlcState[v] == "init" and vState[v] == "phantom"
               or vlcState[v] == "working" and vState[v] in {"valid"}
               for v in V)


def VSpec():
    return VInit() and always(step(VNext(), (vState, vlcState)))
