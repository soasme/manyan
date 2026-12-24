"""Logs that servers copy and extend, never too far apart, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/FiniteMonotonic/DistributedReplicatedLog.tla
"""

from Sequences import *
from Integers import *
from FiniteSets import *

Lag = Constant()
Servers = Constant()
Values = Constant()
assume(Lag in Nat and IsFiniteSet(Servers))

cLogs = Variable()
vars_ = (cLogs,)


# Max, BoundedSeq and IsStrictPrefix of the community's FiniteSetsExt and SequencesExt
def Max(S):
    return choose(x for x in S if all(x >= y for y in S))


def BoundedSeq(S, n):
    return union({functions(range(1, m + 1), S) for m in range(0, n + 1)})


def IsStrictPrefix(s, t):
    return Len(s) < Len(t) and SubSeq(t, 1, Len(s)) == s


def TypeOK():
    return cLogs in functions(Servers, Seq(Values))


def Init():
    return cLogs in functions(Servers, {()})


def Appended(i, j, L):
    return any(cLogs_next == {**cLogs, i: concat(prior, SubSeq(cLogs[j], Len(prior) + 1, Len(prior) + l))}
               for l in range(L - 1, L + 1))


def Copy(i):
    return any(Len(cLogs[j]) > Len(cLogs[i]) and Appended(i, j, Len(cLogs[j]) - Len(cLogs[i])) for j in Servers)


def Extend(i):
    return (all(Len(cLogs[j]) <= Len(cLogs[i]) for j in Servers)
            and any(cLogs_next == {**cLogs, i: concat(prior, s)}
                    for s in BoundedSeq(Values, Lag - Max({Len(cLogs[i]) - Len(cLogs[j]) for j in Servers}))))


def Next():
    return any(Copy(i) or Extend(i) for i in Servers)


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, Extend(s)) and WF(vars_, Copy(s)) for s in Servers)


def Abs(n):
    return -n if n < 0 else n


def BoundedLag():
    return all(Abs(Len(cLogs[i]) - Len(cLogs[j])) <= Lag for i in Servers for j in Servers)


def AllExtending():
    return all(always(eventually(angle(IsStrictPrefix(cLogs[s], cLogs_next[s]), vars_))) for s in Servers)


def InSync():
    return all(always(eventually(cLogs[i] == cLogs[j])) for i in Servers for j in Servers)
