"""The model of the cache with fairness, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/Liveness/MCLiveWriteThroughCache.tla
"""

from LiveWriteThroughCache import *


def MCSend(p, d, oldMemInt, newMemInt):
    return newMemInt == (p, d)


def MCReply(p, d, oldMemInt, newMemInt):
    return newMemInt == (p, d)


MCInitMemInt = {(choose(p for p in Proc), NoVal)}


omem = vmem
octl = {p: "busy" if ctl[p] == "waiting" else ctl[p] for p in Proc}
obuf = buf


def LM_Inner_IInit():
    return (omem in functions(Adr, Val)
            and octl == {p: "rdy" for p in Proc}
            and obuf == {p: NoVal for p in Proc}
            and memInt in InitMemInt)


def LM_Inner_TypeInvariant():
    return (omem in functions(Adr, Val)
            and octl in functions(Proc, {"rdy", "busy", "done"})
            and obuf in functions(Proc, MReq | Val | {NoVal}))


def LM_Inner_Request(p, req):
    return (Send(p, req, memInt, memInt_next)
            and prime(obuf) == {**obuf, p: req}
            and prime(octl) == {**octl, p: "busy"})


def LM_Inner_Req(p):
    return octl[p] == "rdy" and any(LM_Inner_Request(p, req) for req in MReq) and unchanged(omem)


def LM_Inner_Do(p):
    return (octl[p] == "busy"
            and prime(obuf) == {**obuf, p: NoVal if obuf[p].op == "Wr" else omem[obuf[p].adr]}
            and prime(omem) == ({**omem, obuf[p].adr: obuf[p].val} if obuf[p].op == "Wr" else omem)
            and prime(octl) == {**octl, p: "done"}
            and unchanged(memInt))


def LM_Inner_Rsp(p):
    return (octl[p] == "done"
            and Reply(p, obuf[p], memInt, memInt_next)
            and prime(octl) == {**octl, p: "rdy"}
            and unchanged(omem, obuf))


def LM_Inner_INext():
    return any(LM_Inner_Req(p) or LM_Inner_Do(p) or LM_Inner_Rsp(p) for p in Proc)


def LM_Inner_ISpec():
    return LM_Inner_IInit() and always(step(LM_Inner_INext(), (memInt, omem, octl, obuf)))


LM_Inner_vars = (memInt, omem, octl, obuf)


def LM_Inner_EnabledDo(p):
    return octl[p] == "busy"


def LM_Inner_EnabledRsp(p):
    return octl[p] == "done"


def LM_Inner_Liveness():
    return all((always(eventually(not LM_Inner_EnabledDo(p)))
                or always(eventually(angle(LM_Inner_Do(p), LM_Inner_vars))))
               and (always(eventually(not LM_Inner_EnabledRsp(p)))
                    or always(eventually(angle(LM_Inner_Rsp(p), LM_Inner_vars))))
               for p in Proc)


def LM_Inner_Liveness2():
    return all(always(eventually(not (LM_Inner_EnabledDo(p) or LM_Inner_EnabledRsp(p))))
               or always(eventually(angle(LM_Inner_Do(p) or LM_Inner_Rsp(p), LM_Inner_vars)))
               for p in Proc)


def LM_Inner_LISpec():
    return LM_Inner_ISpec() and LM_Inner_Liveness2()


def LM_Inner_LivenessProperty():
    return all(leads_to(octl[p] == "req", octl[p] == "rdy") for p in Proc)
