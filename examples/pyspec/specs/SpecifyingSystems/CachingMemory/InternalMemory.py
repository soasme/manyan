"""The linearizable memory, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/CachingMemory/InternalMemory.tla
"""

from MemoryInterface import *

mem = Variable()
ctl = Variable()
buf = Variable()


def IInit():
    return (mem in functions(Adr, Val)
            and ctl == {p: "rdy" for p in Proc}
            and buf == {p: NoVal for p in Proc}
            and memInt in InitMemInt)


def TypeInvariant():
    return (mem in functions(Adr, Val)
            and ctl in functions(Proc, {"rdy", "busy", "done"})
            and buf in functions(Proc, MReq | Val | {NoVal}))


def Request(p, req):
    return (Send(p, req, memInt, memInt_next)
            and buf_next == {**buf, p: req}
            and ctl_next == {**ctl, p: "busy"})


def Req(p):
    return ctl[p] == "rdy" and any(Request(p, req) for req in MReq) and unchanged(mem)


def Do(p):
    return (ctl[p] == "busy"
            and buf_next == {**buf, p: NoVal if buf[p].op == "Wr" else mem[buf[p].adr]}
            and mem_next == ({**mem, buf[p].adr: buf[p].val} if buf[p].op == "Wr" else mem)
            and ctl_next == {**ctl, p: "done"}
            and unchanged(memInt))


def Rsp(p):
    return (ctl[p] == "done"
            and Reply(p, buf[p], memInt, memInt_next)
            and ctl_next == {**ctl, p: "rdy"}
            and unchanged(mem, buf))


def INext():
    return any(Req(p) or Do(p) or Rsp(p) for p in Proc)


def ISpec():
    return IInit() and always(step(INext(), (memInt, mem, ctl, buf)))
