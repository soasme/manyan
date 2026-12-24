"""An allocator that serves clients in the order of a schedule, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/allocator/SchedulingAllocator.tla
"""

from FiniteSets import *
from Sequences import *
from Naturals import *
from TLC import *

Clients = Constant()
Resources = Constant()
assume(IsFiniteSet(Resources))

unsat = Variable()
alloc = Variable()
sched = Variable()  # the order in which clients are served


def TypeInvariant():
    return (unsat in functions(Clients, subsets(Resources))
            and alloc in functions(Clients, subsets(Resources))
            and sched in Seq(Clients))


def PermSeqs(S):
    perms = {ss: {()} if ss == set() else
             union({{Append(sq, x) for sq in perms[ss.difference({x})]} for x in ss})
             for ss in subsets(S)}
    return perms[S]


def Drop(seq, i):
    return concat(SubSeq(seq, 1, i - 1), SubSeq(seq, i + 1, Len(seq)))


available = Resources.difference(union({alloc[c] for c in Clients}))


def Range(f):
    return {f[x] for x in domain(f)}


toSchedule = {c for c in Clients if unsat[c] != set() and c not in Range(sched)}


def Init():
    return unsat == {c: set() for c in Clients} and alloc == {c: set() for c in Clients} and sched == ()


def Request(c, S):
    return (unsat[c] == set() and alloc[c] == set()
            and S != set() and unsat_next == {**unsat, c: S}
            and unchanged(alloc, sched))


def Allocate(c, S):
    return (S != set() and S.issubset(available & unsat[c])
            and any(sched[i] == c
                    and all(unsat[sched[j]] & S == set() for j in range(1, i - 1 + 1))
                    and sched_next == (Drop(sched, i) if S == unsat[c] else sched)
                    for i in domain(sched))
            and alloc_next == {**alloc, c: prior | S}
            and unsat_next == {**unsat, c: prior.difference(S)})


def Return(c, S):
    return (S != set() and S.issubset(alloc[c])
            and alloc_next == {**alloc, c: prior.difference(S)}
            and unchanged(unsat, sched))


def Schedule():
    return (toSchedule != set()
            and any(sched_next == concat(sched, sq) for sq in PermSeqs(toSchedule))
            and unchanged(unsat, alloc))


def Next():
    return (any(Request(c, S) or Allocate(c, S) or Return(c, S) for c in Clients for S in subsets(Resources))
            or Schedule())


vars_ = (unsat, alloc, sched)


def Liveness():
    return (all(WF(vars_, unsat[c] == set() and Return(c, alloc[c])) for c in Clients)
            and all(WF(vars_, any(Allocate(c, S) for S in subsets(Resources))) for c in Clients)
            and WF(vars_, Schedule()))


def Allocator():
    return Init() and always(step(Next(), vars_)) and Liveness()


def ResourceMutex():
    return all(implies(c1 != c2, alloc[c1] & alloc[c2] == set()) for c1 in Clients for c2 in Clients)


UnscheduledClients = Clients.difference(Range(sched))


def PrevResources(i):
    return (available
            | union({unsat[sched[j]] | alloc[sched[j]] for j in range(1, i - 1 + 1)})
            | union({alloc[c] for c in UnscheduledClients}))


def AllocatorInvariant():
    return (all(unsat[sched[i]] != set() for i in domain(sched))
            and all(unsat[c] != set() for c in toSchedule)
            and all(all(alloc[sched[i]] & unsat[sched[j]] == set() for j in range(1, i - 1 + 1))
                    for i in domain(sched))
            and all(unsat[sched[i]].issubset(PrevResources(i)) for i in domain(sched)))


def ClientsWillReturn():
    return all(leads_to(unsat[c] == set(), alloc[c] == set()) for c in Clients)


def ClientsWillObtain():
    return all(leads_to(r in unsat[c], r in alloc[c]) for c in Clients for r in Resources)


def InfOftenSatisfied():
    return all(always(eventually(unsat[c] == set())) for c in Clients)


def Symmetry():
    return Permutations(Resources)
