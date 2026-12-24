"""Misra's algorithm for the nodes reachable from a root, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MisraReachability/Reachable.tla
"""

from Reachability import *
from Integers import *
from FiniteSets import *

Root = Constant()
assume(Root in Nodes)

Reachable = ReachableFrom({Root})

marked = Variable()
vroot = Variable()
pc = Variable()
vars_ = (marked, vroot, pc)


def Init():
    return marked == set() and vroot == {Root} and pc == "a"


def a():
    return (pc == "a"
            and ((any((marked_next == marked | {v} and vroot_next == vroot | Succ[v]) if v not in marked else
                      (vroot_next == vroot.difference({v}) and unchanged(marked))
                      for v in vroot)
                  and pc_next == "a")
                 if vroot != set() else
                 (pc_next == "Done" and unchanged(marked, vroot))))


def Terminating():
    return pc == "Done" and unchanged(marked, vroot, pc)


def Next():
    return a() or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def Termination():
    return eventually(pc == "Done")


def TypeOK():
    return (marked in subsets(Nodes) and vroot in subsets(Nodes) and pc in {"a", "Done"}
            and implies(pc == "Done", vroot == set()))


def Inv1():
    return TypeOK() and all(Succ[n].issubset(marked | vroot) for n in marked)


def Inv2():
    return marked | ReachableFrom(vroot) == ReachableFrom(marked | vroot)


def Inv3():
    return Reachable == marked | ReachableFrom(vroot)


def PartialCorrectness():
    return implies(pc == "Done", marked == Reachable)
