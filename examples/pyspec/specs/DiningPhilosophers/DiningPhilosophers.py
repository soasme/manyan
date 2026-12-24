"""Philosophers who take their forks in an order that cannot deadlock.

Ported by hand from https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DiningPhilosophers/DiningPhilosophers.tla
(MIT, see specs/LICENSE.md)."""

from Naturals import *
from FiniteSets import *

N = Constant()

assume(N in Nat.difference({0}))

P = range(1, N + 1)


def LeftFork(p):
    return p


def RightFork(p):
    return (p % N) + 1


assume(all(RightFork(p) in P and RightFork(p) != LeftFork(p) for p in P))
assume({RightFork(p) for p in P} == P)

philosophers = Variable()
forks = Variable()
vars = (philosophers, forks)


def TypeOK():
    return philosophers in functions(P, subsets(P)) and forks in subsets(P)


def Init():
    return philosophers == {p: set() for p in P} and forks == range(1, N + 1)


def TakeLeft(p):
    return (implies(p % 2 == 0, philosophers[p] == {RightFork(p)})
            and LeftFork(p) in forks
            and forks_next == forks.difference({LeftFork(p)})
            and philosophers_next == {**philosophers, p: philosophers[p] | {LeftFork(p)}})


def TakeRight(p):
    return (implies(p % 2 == 1, philosophers[p] == {LeftFork(p)})
            and RightFork(p) in forks
            and forks_next == forks.difference({RightFork(p)})
            and philosophers_next == {**philosophers, p: philosophers[p] | {RightFork(p)}})


def Release(p):
    return (philosophers[p] == {LeftFork(p), RightFork(p)}
            and forks_next == forks | {LeftFork(p), RightFork(p)}
            and philosophers_next == {**philosophers, p: set()})


def Next():
    return any(TakeLeft(p) or TakeRight(p) or Release(p) for p in P)


def Spec():
    return (Init()
            and always(step(Next(), vars))
            and all(SF(vars, TakeLeft(p) or TakeRight(p) or Release(p)) for p in P))


def IsEating(p):
    return Cardinality(philosophers[p]) == 2


def NoDeadlock():
    return enabled(Next())


def NoLivelock():
    return always(eventually(any(IsEating(p) for p in P)))


def NoStarvation():
    return all(always(eventually(IsEating(p))) for p in P)


def Alias():
    def ThinkHungryEat(p):
        return ("eating" if IsEating(p) else
                "hungry" if Cardinality(philosophers[p]) == 1 else "thinking")

    return {"philosophers": philosophers, "forks": forks,
            "eating": {p: ThinkHungryEat(p) for p in domain(philosophers)}}
