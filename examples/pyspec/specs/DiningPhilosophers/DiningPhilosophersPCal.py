"""The dining philosophers in PlusCal, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DiningPhilosophers/DiningPhilosophersPCal.tla
"""

from Integers import *

NP = Constant()
assume(NP in Nat.difference({0}))

forks = Variable()
pc = Variable()


def LeftFork(p):
    return p


def RightFork(p):
    return 1 if p == NP else p + 1


def LeftPhilosopher(p):
    return NP if p == 1 else p - 1


def RightPhilosopher(p):
    return 1 if p == NP else p + 1


def IsHoldingBothForks(p):
    return forks[LeftFork(p)].holder == p and forks[RightFork(p)].holder == p


def BothForksAreClean(p):
    return forks[LeftFork(p)].clean and forks[RightFork(p)].clean


def CanEat(p):
    return IsHoldingBothForks(p) and BothForksAreClean(p)


hungry = Variable()
vars_ = (forks, pc, hungry)

ProcSet = range(1, NP + 1)


def Init():
    return (forks == {fork: {"holder": 1 if fork == 2 else fork, "clean": False} for fork in range(1, NP + 1)}
            and hungry == {self: True for self in range(1, NP + 1)}
            and pc == {self: "Loop" for self in ProcSet})


def Loop(self):
    return (pc[self] == "Loop"
            and (forks_next == {**forks, LeftFork(self): {"holder": LeftPhilosopher(self), "clean": True}}
                 if forks[LeftFork(self)].holder == self and not forks[LeftFork(self)].clean else
                 (forks_next == {**forks, RightFork(self): {"holder": RightPhilosopher(self), "clean": True}}
                  if forks[RightFork(self)].holder == self and not forks[RightFork(self)].clean else
                  True and forks_next == forks))
            and ((pc_next == {**pc, self: "Eat"} if CanEat(self) else pc_next == {**pc, self: "Loop"})
                 if hungry[self] else
                 pc_next == {**pc, self: "Think"})
            and unchanged(hungry))


def Think(self):
    return pc[self] == "Think" and hungry_next == {**hungry, self: True} and pc_next == {**pc, self: "Loop"} and forks_next == forks


def Eat(self):
    return (pc[self] == "Eat"
            and hungry_next == {**hungry, self: False}
            and forks_next == {**forks, LeftFork(self): {**prior, "clean": False},
                               RightFork(self): {**prior, "clean": False}}
            and pc_next == {**pc, self: "Loop"})


def Philosopher(self):
    return Loop(self) or Think(self) or Eat(self)


def Next():
    return any(Philosopher(self) for self in range(1, NP + 1))


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, Philosopher(self)) for self in range(1, NP + 1))


def ShareFork(p, q):
    return {LeftFork(p), RightFork(p)} & {LeftFork(q), RightFork(q)} != set()


def TypeOK():
    return (forks in functions(range(1, NP + 1), records(holder=range(1, NP + 1), clean=BOOLEAN))
            and hungry in functions(range(1, NP + 1), BOOLEAN)
            and pc in functions(range(1, NP + 1), {"Loop", "Eat", "Think"}))


def ExclusiveAccess():
    return all(implies(p != q and ShareFork(p, q), not (pc[p] == "Eat" and pc[q] == "Eat"))
               for p in range(1, NP + 1) for q in range(1, NP + 1))


def NobodyStarves():
    return all(always(eventually(not hungry[p])) for p in range(1, NP + 1))
