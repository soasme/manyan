"""An allocator that hands out free resources to whoever asked, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/allocator/SimpleAllocator.tla
"""

from FiniteSets import *
from TLC import *

Clients = Constant()
Resources = Constant()
assume(IsFiniteSet(Resources))

unsat = Variable()  # what each client still waits for
alloc = Variable()  # what each client holds


def TypeInvariant():
    return unsat in functions(Clients, subsets(Resources)) and alloc in functions(Clients, subsets(Resources))


available = Resources.difference(union({alloc[c] for c in Clients}))


def Init():
    return unsat == {c: set() for c in Clients} and alloc == {c: set() for c in Clients}


def Request(c, S):
    return (unsat[c] == set() and alloc[c] == set()
            and S != set() and unsat_next == {**unsat, c: S}
            and unchanged(alloc))


def Allocate(c, S):
    return (S != set() and S.issubset(available & unsat[c])
            and alloc_next == {**alloc, c: prior | S}
            and unsat_next == {**unsat, c: prior.difference(S)})


def Return(c, S):
    return (S != set() and S.issubset(alloc[c])
            and alloc_next == {**alloc, c: prior.difference(S)}
            and unchanged(unsat))


def Next():
    return any(Request(c, S) or Allocate(c, S) or Return(c, S) for c in Clients for S in subsets(Resources))


vars_ = (unsat, alloc)


def SimpleAllocator():
    return (Init() and always(step(Next(), vars_))
            and all(WF(vars_, Return(c, alloc[c])) for c in Clients)
            and all(SF(vars_, any(Allocate(c, S) for S in subsets(Resources))) for c in Clients))


def ResourceMutex():
    return all(implies(c1 != c2, alloc[c1] & alloc[c2] == set()) for c1 in Clients for c2 in Clients)


def ClientsWillReturn():
    return all(leads_to(unsat[c] == set(), alloc[c] == set()) for c in Clients)


def ClientsWillObtain():
    return all(leads_to(r in unsat[c], r in alloc[c]) for c in Clients for r in Resources)


def InfOftenSatisfied():
    return all(always(eventually(unsat[c] == set())) for c in Clients)


def Symmetry():
    return Permutations(Clients) | Permutations(Resources)


def SimpleAllocator2():
    return (Init() and always(step(Next(), vars_))
            and all(WF(vars_, unsat[c] == set() and Return(c, alloc[c])) for c in Clients)
            and all(SF(vars_, any(Allocate(c, S) for S in subsets(Resources))) for c in Clients))
