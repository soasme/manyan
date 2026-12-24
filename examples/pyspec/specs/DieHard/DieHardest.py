"""Two sets of jugs at once: which needs more steps?, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/DieHard/DieHardest.tla
"""

from Naturals import *
from TLC import *


# Functions' and FiniteSetsExt's, which pyspec has none of
def Range(f):
    return {f[x] for x in domain(f)}


def Min(S):
    return choose(x for x in S if all(x <= y for y in S))


def Max(S):
    return choose(x for x in S if all(x >= y for y in S))


def HasSolution(capacity, goal):
    def Div(d, n):
        return any(n == d * k for k in range(0, n + 1))

    def CDivisors(S):
        return {d for d in range(1, Min(S) + 1) if all(Div(d, n) for n in S)}

    def GCD(S):
        return 0 if S == set() else Max(CDivisors(S))

    return goal <= Max(Range(capacity)) and Div(GCD(Range(capacity).difference({0})), goal)


Capacities = Constant()
Goal = Constant()
assume(TLCGet("config").mode == "bfs" and TLCGet("config").worker == 1)
assume(Capacities[1] != Capacities[2])
assume(HasSolution(Capacities[1], Goal) and HasSolution(Capacities[2], Goal))

c1 = Variable()
c2 = Variable()
s1 = Variable()
s2 = Variable()
vars_ = (c1, c2, s1, s2)

D1 = instance("DieHarder", Jug=domain(Capacities[1]), Capacity=Capacities[1], Goal=Goal, contents=c1)
D2 = instance("DieHarder", Jug=domain(Capacities[2]), Capacity=Capacities[2], Goal=Goal, contents=c2)


def Init():
    return D1.Init() and D2.Init() and s1 == 0 and s2 == 0


def NextParallel():
    return D1.Next() and D2.Next() and unchanged(s1, s2)


def NextParallelFreeze():
    return ((unchanged(c1) if Goal in Range(c1) else D1.Next())
            and (unchanged(c2) if Goal in Range(c2) else D2.Next())
            and unchanged(s1, s2))


assume(TLCSet(2, 999) and TLCSet(3, 999))


def NextParallelGlobalFreeze():
    return ((unchanged(c1) if TLCGet("level") >= TLCGet(2) else D1.Next())
            and (unchanged(c2) if TLCGet("level") >= TLCGet(3) else D2.Next())
            and implies(Goal in Range(prime(c1)) and TLCGet(2) == 999, TLCSet(2, TLCGet("level") + 1))
            and implies(Goal in Range(prime(c2)) and TLCGet(3) == 999, TLCSet(3, TLCGet("level") + 1))
            and unchanged(s1, s2))


def NextInterleaved():
    return (D1.Next() and unchanged(c2, s2) and s1_next == s1 + 1
            or D2.Next() and unchanged(c1, s1) and s2_next == s2 + 1)


def Spec():
    return Init() and always(step(NextInterleaved(), vars_))


def NotSolved():
    return not (Goal in Range(c1) and Goal in Range(c2))
