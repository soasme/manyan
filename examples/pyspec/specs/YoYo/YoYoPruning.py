"""Yo-Yo leader election with pruning, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/YoYo/YoYoPruning.tla
"""

from TLC import *
from Integers import *
from FiniteSets import *

Nodes = Constant()
Edges = Constant()


def Neighbors(n):
    return {m for m in Nodes if {m, n} in Edges}


def Reached(S):
    T = S | {m for m in Nodes if any(m in Neighbors(n) for n in S)}
    return S if T == S else Reached(T)


# IsUndirectedGraph and IsStronglyConnected of the community's UndirectedGraphs
assume(Nodes.issubset(Int)
       and Nodes != set()
       and all(any(e == {a, b} for a in Nodes for b in Nodes) for e in Edges)
       and all(Reached({n}) == Nodes for n in Nodes))


def Min(S):
    return choose(x for x in S if all(x <= y for y in S))


active = Variable()
phase = Variable()
incoming = Variable()
outgoing = Variable()
mailbox = Variable()
vars_ = (active, phase, incoming, outgoing, mailbox)


def kind(n):
    return ("leader" if incoming[n] == set() and outgoing[n] == set() else
            ("source" if incoming[n] == set() else ("sink" if outgoing[n] == set() else "internal")))


Messages = (records(phase={"down"}, sndr=Nodes, val=Nodes)
            | records(phase={"up"}, sndr=Nodes, reply={"yes", "no"}, prune=BOOLEAN))


def downMsg(s, v):
    return {"phase": "down", "sndr": s, "val": v}


def upMsg(s, r, p):
    return {"phase": "up", "sndr": s, "reply": r, "prune": p}


def TypeOK():
    return (active in functions(Nodes, BOOLEAN)
            and phase in functions(Nodes, {"down", "up"})
            and incoming in functions(Nodes, subsets(Nodes))
            and all(incoming[n].issubset(Neighbors(n)) for n in Nodes)
            and outgoing in functions(Nodes, subsets(Nodes))
            and all(outgoing[n].issubset(Neighbors(n)) for n in Nodes)
            and mailbox in functions(Nodes, subsets(Messages))
            and all(all(implies(msg.phase == "down",
                                n in outgoing[msg.sndr]
                                and all(implies(mm.phase == "down" and mm.sndr == msg.sndr, mm == msg)
                                        for mm in mailbox[n]))
                        and implies(msg.phase == "up",
                                    msg.sndr in outgoing[n]
                                    and all(implies(mm.phase == "up" and mm.sndr == msg.sndr, mm == msg)
                                            for mm in mailbox[n]))
                        for msg in mailbox[n])
                    for n in Nodes))


def Init():
    return (active == {n: True for n in Nodes}
            and phase == {n: "down" for n in Nodes}
            and incoming == {n: {m for m in Neighbors(n) if m < n} for n in Nodes}
            and outgoing == {n: {m for m in Neighbors(n) if m > n} for n in Nodes}
            and mailbox == {n: set() for n in Nodes})


def DownSource(n):
    return (active[n]
            and kind(n) == "source"
            and phase[n] == "down"
            and mailbox_next == {m: mailbox[m] | {downMsg(n, n)} if m in outgoing[n] else mailbox[m] for m in Nodes}
            and phase_next == {**phase, n: "up"}
            and unchanged(active, incoming, outgoing))


def DownOther(n):
    downMsgs = {msg for msg in mailbox[n] if msg.phase == "down"}
    min_ = Min({msg.val for msg in downMsgs})
    return (active[n]
            and kind(n) in {"internal", "sink"}
            and phase[n] == "down"
            and {msg.sndr for msg in downMsgs} == incoming[n]
            and mailbox_next == {m: mailbox[m] | {downMsg(n, min_)} if m in outgoing[n] else mailbox[m] for m in Nodes}
            and phase_next == {**phase, n: "up"}
            and unchanged(active, incoming, outgoing))


def Down(n):
    return DownSource(n) or DownOther(n)


def UpSource(n):
    upMsgs = {msg for msg in mailbox[n] if msg.phase == "up"}
    noSndrs = {msg.sndr for msg in {mm for mm in upMsgs if mm.reply == "no"}}
    pruned = {msg.sndr for msg in {mm for mm in upMsgs if mm.prune}}
    return (active[n]
            and kind(n) == "source"
            and phase[n] == "up"
            and {msg.sndr for msg in upMsgs} == outgoing[n]
            and mailbox_next == {**mailbox, n: mailbox[n].difference(upMsgs)}
            and incoming_next == {**incoming, n: noSndrs.difference(pruned)}
            and outgoing_next == {**outgoing, n: prior.difference(noSndrs | pruned)}
            and phase_next == {**phase, n: "down"}
            and active_next == active)


def UpOther(n):
    upMsgs = {msg for msg in mailbox[n] if msg.phase == "up"}
    noSndrs = {msg.sndr for msg in {mm for mm in upMsgs if mm.reply == "no"}}
    pruned = {msg.sndr for msg in {mm for mm in upMsgs if mm.prune}}
    downMsgs = {msg for msg in mailbox[n] if msg.phase == "down" and msg.sndr in incoming[n]}
    valsRcvd = {msg.val for msg in downMsgs}

    def senders(v):
        return {m for m in incoming[n] if downMsg(m, v) in downMsgs}

    def valSent(m):
        return choose(msg for msg in downMsgs if msg.sndr == m).val

    isLoneSink = kind(n) == "sink" and Cardinality(incoming[n]) == 1
    min_ = Min({msg.val for msg in downMsgs})
    minSndrs = {msg.sndr for msg in {mm for mm in downMsgs if mm.val == min_}}
    return (active[n]
            and kind(n) in {"internal", "sink"}
            and phase[n] == "up"
            and {msg.sndr for msg in upMsgs} == outgoing[n]
            and any((mailbox_next == {m: (mailbox[m] | {upMsg(n, "yes" if m in minSndrs else "no",
                                                              m != keep[valSent(m)] or isLoneSink)}
                                          if m in incoming[n] else
                                          (mailbox[m].difference(upMsgs | downMsgs) if m == n else mailbox[m]))
                                      for m in Nodes}
                     and incoming_next == {**incoming, n: set() if isLoneSink else {keep[min_]}}
                     and outgoing_next == {**outgoing, n: prior.difference(pruned)
                                           | {keep[v] for v in valsRcvd.difference({min_})}}
                     if noSndrs == set() else
                     mailbox_next == {m: (mailbox[m] | {upMsg(n, "no", m != keep[valSent(m)])}
                                          if m in incoming[n] else
                                          (mailbox[m].difference(upMsgs | downMsgs) if m == n else mailbox[m]))
                                      for m in Nodes}
                     and incoming_next == {**incoming, n: noSndrs.difference(pruned)}
                     and outgoing_next == {**outgoing, n: prior.difference(noSndrs | pruned)
                                           | {keep[v] for v in valsRcvd}})
                    and active_next == {**active, n: not isLoneSink}
                    for keep in {f for f in functions(valsRcvd, incoming[n])
                                 if all(f[v] in senders(v) for v in valsRcvd)})
            and phase_next == {**phase, n: "down"})


def Up(n):
    return UpSource(n) or UpOther(n)


def Next():
    return any(Down(n) or Up(n) for n in Nodes)


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def MoreThanOneSource():
    return any(s1 != s2 and kind(s1) == "source" and kind(s2) == "source" for s1 in Nodes for s2 in Nodes)


def NeighborInv():
    return all(all(equiv(m in outgoing[n],
                     n in incoming[m]
                     or (n in outgoing[m]
                         and (upMsg(n, "no", False) in mailbox[m] or upMsg(m, "no", False) in mailbox[n]))
                     or (n not in incoming[m] | outgoing[m]
                         and any(upMsg(m, r, True) in mailbox[n] for r in {"yes", "no"})))
               for n in Nodes)
               for m in Nodes)


def NoNewSource():
    return always(step(all(implies(prime(kind(n)) == "source", kind(n) == "source") for n in Nodes), vars_))


def Termination():
    return all((kind(n) == "leader" if n == Min(Nodes) else not active[n]) and mailbox[n] == set()
               for n in Nodes)


def Liveness():
    return eventually(Termination())


def FinishIffTerminated():
    return equiv(not enabled(Next()), Termination())
