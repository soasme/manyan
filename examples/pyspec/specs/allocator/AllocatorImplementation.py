"""The scheduling allocator and its clients over a network, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/allocator/AllocatorImplementation.tla
"""

from FiniteSets import *
from Sequences import *
from Naturals import *

Clients = Constant()
Resources = Constant()
assume(IsFiniteSet(Resources))

unsat = Variable()
alloc = Variable()
sched = Variable()
requests = Variable()
holding = Variable()
network = Variable()

Sched = instance("SchedulingAllocator")

Messages = records(type={"request", "allocate", "return"}, clt=Clients, rsrc=subsets(Resources))


def TypeInvariant():
    return (Sched.TypeInvariant()
            and requests in functions(Clients, subsets(Resources))
            and holding in functions(Clients, subsets(Resources))
            and network in subsets(Messages))


def Init():
    return (Sched.Init()
            and requests == {c: set() for c in Clients}
            and holding == {c: set() for c in Clients}
            and network == set())


def Request(c, S):
    return (requests[c] == set() and holding[c] == set()
            and S != set() and requests_next == {**requests, c: S}
            and network_next == network | {{"type": "request", "clt": c, "rsrc": S}}
            and unchanged(unsat, alloc, sched, holding))


def RReq(m):
    return (m in network and m.type == "request"
            and alloc[m.clt] == set()
            and unsat_next == {**unsat, m.clt: m.rsrc}
            and network_next == network.difference({m})
            and unchanged(alloc, sched, requests, holding))


def Allocate(c, S):
    return (Sched.Allocate(c, S)
            and network_next == network | {{"type": "allocate", "clt": c, "rsrc": S}}
            and unchanged(requests, holding))


def RAlloc(m):
    return (m in network and m.type == "allocate"
            and holding_next == {**holding, m.clt: prior | m.rsrc}
            and requests_next == {**requests, m.clt: prior.difference(m.rsrc)}
            and network_next == network.difference({m})
            and unchanged(unsat, alloc, sched))


def Return(c, S):
    return (S != set() and S.issubset(holding[c])
            and holding_next == {**holding, c: prior.difference(S)}
            and network_next == network | {{"type": "return", "clt": c, "rsrc": S}}
            and unchanged(unsat, alloc, sched, requests))


def RRet(m):
    return (m in network and m.type == "return"
            and alloc_next == {**alloc, m.clt: prior.difference(m.rsrc)}
            and network_next == network.difference({m})
            and unchanged(unsat, sched, requests, holding))


def Schedule():
    return Sched.Schedule() and unchanged(requests, holding, network)


def Next():
    return (any(Request(c, S) or Allocate(c, S) or Return(c, S) for c in Clients for S in subsets(Resources))
            or any(RReq(m) or RAlloc(m) or RRet(m) for m in network)
            or Schedule())


vars_ = (unsat, alloc, sched, requests, holding, network)


def Liveness():
    return (all(WF(vars_, requests[c] == set() and Return(c, holding[c])) for c in Clients)
            and all(WF(vars_, any(Allocate(c, S) for S in subsets(Resources))) for c in Clients)
            and WF(vars_, Schedule())
            and all(WF(vars_, RReq(m)) and WF(vars_, RAlloc(m)) and WF(vars_, RRet(m)) for m in Messages))


def Specification():
    return Init() and always(step(Next(), vars_)) and Liveness()


def RequestsInTransit(c):
    return {msg.rsrc for msg in {m for m in network if m.type == "request" and m.clt == c}}


def AllocsInTransit(c):
    return {msg.rsrc for msg in {m for m in network if m.type == "allocate" and m.clt == c}}


def ReturnsInTransit(c):
    return {msg.rsrc for msg in {m for m in network if m.type == "return" and m.clt == c}}


def Invariant():
    return (Sched.AllocatorInvariant()
            and all(Cardinality(RequestsInTransit(c)) <= 1
                    and requests[c] == unsat[c] | union(RequestsInTransit(c)) | union(AllocsInTransit(c))
                    and alloc[c] == holding[c] | union(AllocsInTransit(c)) | union(ReturnsInTransit(c))
                    for c in Clients))


def ResourceMutex():
    return all(implies(holding[c1] & holding[c2] != set(), c1 == c2) for c1 in Clients for c2 in Clients)


def ClientsWillReturn():
    return all(leads_to(requests[c] == set(), holding[c] == set()) for c in Clients)


def ClientsWillObtain():
    return all(leads_to(r in requests[c], r in holding[c]) for c in Clients for r in Resources)


def InfOftenSatisfied():
    return all(always(eventually(requests[c] == set())) for c in Clients)


def SchedAllocator():
    return Sched.Allocator()
