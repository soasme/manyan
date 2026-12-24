"""Members that leave a group on a stale view of it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/StaleViewShrink/StaleShrink.tla
"""

from Naturals import *
from FiniteSets import *
from Sequences import *

Nodes = Constant()
R = Constant()
L = Constant()
D = Constant()
Rule = Constant()

assume(Nodes.issubset(Nat) and Nodes != set()
       and R in Nat and L in Nat.difference({0}) and D in Nat.difference({0})
       and Rule in {"tb", "patient"})

Span = D + 2 * L + 1

Horizon = Span + D + 2 + (Cardinality(Nodes) * (D + 2 * L + 2) if Rule == "patient" else 0)

now = Variable()
holds = Variable()
intent = Variable()
announced = Variable()
snapshots = Variable()
vars_ = (now, holds, intent, announced, snapshots)


def TypeOK():
    return (now in range(0, Horizon + 1)
            and holds in subsets(Nodes)
            and intent in functions(Nodes, range(0, Horizon + D + 1))
            and announced in subsets(Nodes)
            and snapshots in Seq(product(subsets(Nodes), subsets(Nodes)))
            and Len(snapshots) <= L)


Announcers = {n for n in Nodes if intent[n] != 0}


def Init():
    return (now == 0
            and holds == Nodes
            and intent == {n: 0 for n in Nodes}
            and announced == set()
            and snapshots == ())


def View(a):
    return snapshots[Len(snapshots) - a + 1] if now >= a else (Nodes, set())


def Decide(n, view):
    hs = view[1]
    its = view[2]
    lower = {m for m in its if m < n}
    higher = {m for m in its if m > n}
    eff = Cardinality(hs.difference({n}).difference(its.difference({n})))
    return (("go" if Cardinality(hs.difference({n}).difference(lower)) >= R else "withdraw")
            if Rule == "tb" else
            ("go" if eff >= R else "wait" if higher != set() and lower == set() else "withdraw"))


def Announce(n):
    return (now < Span
            and n in holds
            and n not in announced
            and intent_next == {**intent, n: now + D}
            and announced_next == announced | {n}
            and unchanged(now, holds, snapshots))


def Follow(n, d):
    return (holds_next == (holds.difference({n}) if d == "go" else holds)
            and intent_next == {**intent, n: now + 1 if d == "wait" else 0})


def Recheck(n):
    return (n in holds
            and intent[n] == now
            and intent[n] != 0
            and any(Follow(n, Decide(n, View(a))) for a in range(1, L + 1))
            and unchanged(now, announced, snapshots))


def Keep(s):
    return snapshots_next == (Tail(s) if Len(s) > L else s)


def AdvanceTime():
    return (now < Horizon
            and all(intent[n] != now or intent[n] == 0 for n in holds)
            and now_next == now + 1
            and Keep(Append(snapshots, (holds, Announcers)))
            and unchanged(holds, intent, announced))


def Done():
    return now == Horizon and unchanged(now, holds, intent, announced, snapshots)


def Next():
    return any(Announce(n) or Recheck(n) for n in Nodes) or AdvanceTime() or Done()


def Spec():
    return Init() and always(step(Next(), vars_))


def Safety():
    return Cardinality(holds) >= R


def Progress():
    return implies(now == Horizon and announced != set() and Cardinality(Nodes) > R, holds != Nodes)
