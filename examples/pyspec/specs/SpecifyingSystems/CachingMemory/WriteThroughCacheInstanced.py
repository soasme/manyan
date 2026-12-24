"""A write-through cache, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/CachingMemory/WriteThroughCacheInstanced.tla
"""

from Naturals import *
from Sequences import *
from MemoryInterface import *

wmem = Variable()
ctl = Variable()
buf = Variable()
cache = Variable()
memQ = Variable()

QLen = Constant()
assume(QLen in Nat and QLen > 0)


def M_IInit():
    return (wmem in functions(Adr, Val)
            and ctl == {p: "rdy" for p in Proc}
            and buf == {p: NoVal for p in Proc}
            and memInt in InitMemInt)


def M_TypeInvariant():
    return (wmem in functions(Adr, Val)
            and ctl in functions(Proc, {"rdy", "busy", "done"})
            and buf in functions(Proc, MReq | Val | {NoVal}))


def Request(p, req):
    return (Send(p, req, memInt, memInt_next)
            and buf_next == {**buf, p: req}
            and ctl_next == {**ctl, p: "busy"})


def M_Req(p):
    return ctl[p] == "rdy" and any(Request(p, req) for req in MReq) and unchanged(wmem)


def M_Do(p):
    return (ctl[p] == "busy"
            and buf_next == {**buf, p: NoVal if buf[p].op == "Wr" else wmem[buf[p].adr]}
            and wmem_next == ({**wmem, buf[p].adr: buf[p].val} if buf[p].op == "Wr" else wmem)
            and ctl_next == {**ctl, p: "done"}
            and unchanged(memInt))


def M_Rsp(p):
    return (ctl[p] == "done"
            and Reply(p, buf[p], memInt, memInt_next)
            and ctl_next == {**ctl, p: "rdy"}
            and unchanged(wmem, buf))


def M_INext():
    return any(M_Req(p) or M_Do(p) or M_Rsp(p) for p in Proc)


def M_ISpec():
    return M_IInit() and always(step(M_INext(), (memInt, wmem, ctl, buf)))


def Init():
    return M_IInit() and cache == {p: {a: NoVal for a in Adr} for p in Proc} and memQ == ()


def TypeInvariant():
    return (wmem in functions(Adr, Val)
            and ctl in functions(Proc, {"rdy", "busy", "waiting", "done"})
            and buf in functions(Proc, MReq | Val | {NoVal})
            and cache in functions(Proc, functions(Adr, Val | {NoVal}))
            and memQ in Seq(product(Proc, MReq)))


def Coherence():
    return all(implies(NoVal not in {cache[p][a], cache[q][a]}, cache[p][a] == cache[q][a])
               for p in Proc for q in Proc for a in Adr)


def Req(p):
    return M_Req(p) and unchanged(cache, memQ)


def Rsp(p):
    return M_Rsp(p) and unchanged(cache, memQ)


def RdMiss(p):
    return (ctl[p] == "busy" and buf[p].op == "Rd"
            and cache[p][buf[p].adr] == NoVal
            and Len(memQ) < QLen
            and memQ_next == Append(memQ, (p, buf[p]))
            and ctl_next == {**ctl, p: "waiting"}
            and unchanged(memInt, wmem, buf, cache))


def DoRd(p):
    return (ctl[p] in {"busy", "waiting"}
            and buf[p].op == "Rd"
            and cache[p][buf[p].adr] != NoVal
            and buf_next == {**buf, p: cache[p][buf[p].adr]}
            and ctl_next == {**ctl, p: "done"}
            and unchanged(memInt, wmem, cache, memQ))


def DoWr(p):
    r = buf[p]
    return (ctl[p] == "busy" and r.op == "Wr"
            and Len(memQ) < QLen
            and cache_next == {q: {**cache[q], r.adr: r.val} if p == q or cache[q][r.adr] != NoVal else cache[q]
                               for q in Proc}
            and memQ_next == Append(memQ, (p, r))
            and buf_next == {**buf, p: NoVal}
            and ctl_next == {**ctl, p: "done"}
            and unchanged(memInt, wmem))


def Written(i):
    return (wmem if i == 0 else
            (Written(i - 1) if memQ[i][2].op == "Rd" else
             {**Written(i - 1), memQ[i][2].adr: memQ[i][2].val}))


vmem = Written(Len(memQ))


def MemQWr():
    r = Head(memQ)[2]
    return (memQ != () and r.op == "Wr"
            and wmem_next == {**wmem, r.adr: r.val}
            and memQ_next == Tail(memQ)
            and unchanged(memInt, buf, ctl, cache))


def MemQRd():
    p = Head(memQ)[1]
    r = Head(memQ)[2]
    return (memQ != () and r.op == "Rd"
            and memQ_next == Tail(memQ)
            and cache_next == {**cache, p: {**prior, r.adr: vmem[r.adr]}}
            and unchanged(memInt, wmem, buf, ctl))


def Evict(p, a):
    return (implies(ctl[p] == "waiting", buf[p].adr != a)
            and cache_next == {**cache, p: {**prior, a: NoVal}}
            and unchanged(memInt, wmem, buf, ctl, memQ))


def Next():
    return (any(Req(p) or Rsp(p) or RdMiss(p) or DoRd(p) or DoWr(p) or any(Evict(p, a) for a in Adr)
                for p in Proc)
            or MemQWr() or MemQRd())


def Spec():
    return Init() and always(step(Next(), (memInt, wmem, buf, ctl, cache, memQ)))
