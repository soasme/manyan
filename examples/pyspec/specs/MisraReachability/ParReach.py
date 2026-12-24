"""Misra's algorithm run by several processes, which refines Reachable.py, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MisraReachability/ParReach.tla
"""

from Reachability import *
from Integers import *
from FiniteSets import *

Root = Constant()
Procs = Constant()
assume(Root in Nodes)
assume(Procs != set() and IsFiniteSet(Procs))

Reachable = ReachableFrom({Root})

marked = Variable()
vroot = Variable()
pc = Variable()
u = Variable()
toVroot = Variable()
vars_ = (marked, vroot, pc, u, toVroot)

ProcSet = Procs


def Init():
    return (marked == set()
            and vroot == {Root}
            and u == {self: Root for self in Procs}
            and toVroot == {self: set() for self in Procs}
            and pc == {self: "a" for self in ProcSet})


def a(self):
    return (pc[self] == "a"
            and ((any(u_next == {**u, self: v} for v in vroot) and pc_next == {**pc, self: "b"})
                 if vroot != set() else
                 (pc_next == {**pc, self: "Done"} and u_next == u))
            and unchanged(marked, vroot, toVroot))


def b(self):
    return (pc[self] == "b"
            and ((marked_next == marked | {u[self]}
                  and toVroot_next == {**toVroot, self: Succ[u[self]]}
                  and pc_next == {**pc, self: "c"}
                  and vroot_next == vroot)
                 if u[self] not in marked else
                 (vroot_next == vroot.difference({u[self]})
                  and pc_next == {**pc, self: "a"}
                  and unchanged(marked, toVroot)))
            and u_next == u)


def c(self):
    return (pc[self] == "c"
            and ((any(vroot_next == vroot | {w}
                      and toVroot_next == {**toVroot, self: toVroot[self].difference({w})}
                      for w in toVroot[self])
                  and pc_next == {**pc, self: "c"})
                 if toVroot[self] != set() else
                 (pc_next == {**pc, self: "a"} and unchanged(vroot, toVroot)))
            and unchanged(marked, u))


def p(self):
    return a(self) or b(self) or c(self)


def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(marked, vroot, pc, u, toVroot)


def Next():
    return any(p(self) for self in Procs) or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, p(self)) for self in Procs)


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))


def Inv():
    return (marked in subsets(Nodes)
            and vroot in subsets(Nodes)
            and u in functions(Procs, Nodes)
            and toVroot in functions(Procs, subsets(Nodes))
            and pc in functions(Procs, {"a", "b", "c", "Done"})
            and all(implies(pc[q] in {"a", "b", "Done"}, toVroot[q] == set())
                    and implies(pc[q] == "b", u[q] in vroot | marked)
                    for q in Procs))


vrootBar = vroot | union({toVroot[i] for i in Procs})

pcBar = "Done" if all(pc[q] == "Done" for q in Procs) else "a"

R = instance("Reachable", vroot=vrootBar, pc=pcBar)


def Refines():
    return R.Spec()
