"""Huang's termination detection by weight throwing, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/Huang/Huang.tla
"""

from Naturals import *
from Sequences import *
from DyadicRationals import *

Procs = Constant()
Leader = Constant()
assume(Leader in Procs)

active = Variable()
weight = Variable()
msgs = Variable()

vars_ = (active, weight, msgs)


def RemoveAt(s, i):
    return concat(SubSeq(s, 1, i - 1), SubSeq(s, i + 1, Len(s)))


def FoldFunction(op, base, fun):
    """Community modules' fold of a function's values, for an op that commutes."""
    def Fold(S):
        x = choose(x for x in S if True)
        return base if S == set() else op(fun[x], Fold(S.difference({x})))

    return Fold(domain(fun))


def Sum(fun, set_):
    p = choose(p for p in set_ if True)
    return (Zero if set_ == set()
            else Add(FoldFunction(lambda a, b: Add(a, b), Zero, fun[p]), Sum(fun, set_.difference({p}))))


def TypeOK():
    M = Sum(msgs, Procs)
    return (active in functions(Procs, BOOLEAN)
            and all(all(IsDyadicRational(msgs[p][i]) for i in range(1, Len(msgs[p]) + 1)) for p in Procs)
            and all(IsDyadicRational(weight[p]) for p in Procs)
            and Add(FoldFunction(lambda a, b: Add(a, b), Zero, weight), M) == One)


def Init():
    return (active == {p: True if p == Leader else False for p in Procs}
            and weight == {p: One if p == Leader else Zero for p in Procs}
            and msgs in functions(Procs, {()}))


def SendMsg(p):
    return (active[p]
            and any(weight_next == {**weight, p: Half(weight[p])}
                    and msgs_next == {**msgs, q: Append(prior, weight_next[p])}
                    for q in Procs)
            and unchanged((active,)))


def RcvMsg(p):
    return any(active_next == {**active, p: True}
               and weight_next == {**weight, p: Add(prior, msgs[p][i])}
               and msgs_next == {**msgs, p: RemoveAt(prior, i)}
               for i in range(1, Len(msgs[p]) + 1))


def Idle(p):
    return (active[p]
            and active_next == {**active, p: False}
            and msgs_next == {**msgs, Leader: Append(prior, weight[p])}
            and weight_next == {**weight, p: Zero})


def IdleLdr():
    return active[Leader] and active_next == {**active, Leader: False} and unchanged(weight, msgs)


def RcvLdr():
    return any(weight_next == {**weight, Leader: Add(prior, msgs[Leader][i])}
               and msgs_next == {**msgs, Leader: RemoveAt(prior, i)}
               and unchanged(active)
               for i in range(1, Len(msgs[Leader]) + 1))


def Next():
    return (any(SendMsg(p) for p in Procs)
            or any(RcvMsg(p) or Idle(p) for p in Procs.difference({Leader}))
            or RcvLdr() or IdleLdr())


def Spec():
    return (Init()
            and always(step(Next(), vars_))
            and WF(vars_, RcvLdr())
            and WF(vars_, IdleLdr())
            and all(WF(vars_, RcvMsg(p)) for p in Procs.difference({Leader}))
            and all(WF(vars_, Idle(p)) for p in Procs.difference({Leader})))


def TerminationDetected():
    return not active[Leader] and weight[Leader] == One


def Terminated():
    return all(not active[p] and msgs[p] == () for p in Procs)


def Safe():
    return always(implies(TerminationDetected(), always(Terminated())))


def Live():
    return leads_to(Terminated(), TerminationDetected())


def StateConstraint():
    return all(weight[p].den <= 8 for p in Procs)


def Alias():
    return {"active": {p for p in Procs if active[p]},
            "weights": {p: PrettyPrint(weight[p]) for p in {q for q in Procs if weight[q] != Zero}},
            "msgs": {p: {i: PrettyPrint(msgs[p][i]) for i in range(1, Len(msgs[p]) + 1)}
                     for p in {q for q in Procs if msgs[q] != ()}}}
