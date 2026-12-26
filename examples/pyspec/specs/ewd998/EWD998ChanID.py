"""Safra's termination detection on a ring of named nodes, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd998/EWD998ChanID.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *

Node = Constant()
assume(IsFiniteSet(Node) and Node != set())

N = Cardinality(Node)


def AntiFunction(f):
    return {t: choose(s for s in domain(f) if f[s] == t) for t in {f[x] for x in domain(f)}}


def Walk(S, r, i):
    seq = Walk(S, r, i - 1)
    return (choose(s for s in S if True),) if i == 1 else concat((r[Head(seq)],), seq)


def IsSimpleCycle(S, r):
    seq = Walk(S, r, Cardinality(S))
    return {seq[i] for i in domain(seq)} == S


def Merge(n, r, l):
    def max_(a, b):
        return a if a > b else b

    return {m: l[m] + 1 if m == n else max_(r[m], l[m]) for m in domain(l)}


Initiator = choose(n for n in Node if True)

RingOfNodes = choose(r for r in functions(Node, Node) if IsSimpleCycle(Node, r))

nat2node = {i: Initiator if i == 0 else AntiFunction(RingOfNodes)[nat2node[i - 1]] for i in range(0, N - 1 + 1)}

node2nat = AntiFunction(nat2node)

Color = {"white", "black"}

active = Variable()
color = Variable()
counter = Variable()
inbox = Variable()
clock = Variable()
passes = Variable()

vars_ = (active, color, counter, inbox, clock, passes)


def RemoveAt(s, i):
    return concat(SubSeq(s, 1, i - 1), SubSeq(s, i + 1, Len(s)))


def terminated():
    return all(not active[n]
               and {m: Len(SelectSeq(inbox[m], lambda msg: msg.type == "pl")) for m in Node}[n] == 0
               for n in Node)


def Init():
    return (clock == {n: {m: 1 if m == Initiator else 0 for m in Node} if n == Initiator else {m: 0 for m in Node}
                      for n in Node}
            and counter == {n: 0 for n in Node}
            and inbox == {n: ({"type": "tok", "q": 0, "color": "black", "vc": clock[n]},)
                          if n == nat2node[N - 2] else () for n in Node}
            and active in functions(Node, {False})
            and color in functions(Node, {"black"})
            and passes == (0 if terminated() else -1))


def InitiateProbe(n):
    return (n == Initiator
            and any(inbox[Initiator][j].type == "tok"
                    and clock_next == {**clock, n: Merge(n, inbox[n][j].vc, prior)}
                    and (inbox[Initiator][j].color == "black"
                         or color[Initiator] == "black"
                         or counter[Initiator] + inbox[Initiator][j].q != 0)
                    and inbox_next == {**inbox,
                                       RingOfNodes[Initiator]: Append(prior, {"type": "tok", "q": 0, "color": "white",
                                                                              "vc": clock_next[n]}),
                                       Initiator: RemoveAt(prior, j)}
                    for j in range(1, Len(inbox[Initiator]) + 1))
            and color_next == {**color, Initiator: "white"}
            and unchanged(active, counter)
            and passes_next == (passes + 1 if passes >= 0 else passes))


def PassToken(n):
    def passed(j):
        tkn = inbox[n][j]
        return inbox_next == {**inbox,
                              RingOfNodes[n]: Append(prior, {**tkn, "q": tkn.q + counter[n],
                                                             "color": "black" if color[n] == "black" else tkn.color,
                                                             "vc": clock_next[n]}),
                              n: RemoveAt(prior, j)}

    return (n != Initiator
            and not active[n]
            and any(inbox[n][j].type == "tok"
                    and clock_next == {**clock, n: Merge(n, inbox[n][j].vc, prior)}
                    and passed(j)
                    for j in range(1, Len(inbox[n]) + 1))
            and color_next == {**color, n: "white"}
            and unchanged(active, counter)
            and passes_next == (passes + 1 if passes >= 0 else passes))


def System(n):
    return InitiateProbe(n) or PassToken(n)


def SendMsg(n):
    return (active[n]
            and counter_next == {**counter, n: prior + 1}
            and clock_next == {**clock, n: {**prior, n: prior + 1}}
            and any(inbox_next == {**inbox, j: Append(prior, {"type": "pl", "src": n, "vc": clock_next[n]})}
                    for j in Node.difference({n}))
            and unchanged(active, color, passes))


def RecvMsg(n):
    return (counter_next == {**counter, n: prior - 1}
            and color_next == {**color, n: "black"}
            and active_next == {**active, n: True}
            and any(inbox[n][j].type == "pl"
                    and inbox_next == {**inbox, n: RemoveAt(prior, j)}
                    and clock_next == {**clock, n: Merge(n, inbox[n][j].vc, prior)}
                    for j in range(1, Len(inbox[n]) + 1))
            and unchanged(passes))


def Deactivate(n):
    return (active[n]
            and active_next == {**active, n: False}
            and clock_next == {**clock, n: {**prior, n: prior + 1}}
            and unchanged(color, inbox, counter)
            and passes_next == (0 if prime(terminated()) else passes))


def Environment(n):
    return SendMsg(n) or RecvMsg(n) or Deactivate(n)


def Next(n):
    return System(n) or Environment(n)


def Spec():
    return (Init() and always(step(any(Next(n) for n in Node), vars_))
            and all(WF(vars_, System(n)) for n in Node))


def Max3TokenRounds():
    return passes <= 3 * N


def Node2Nat(fcn):
    return {i: fcn[nat2node[i]] for i in range(0, N - 1 + 1)}


def MapSeq(seq, Op):
    return {i: Op(seq[i]) for i in range(1, Len(seq) + 1)}


def EWD998ChanInbox():
    return {n: MapSeq(inbox[n], lambda m: {"type": "pl"} if m.type == "pl"
                      else ({"type": "tok", "q": m.q, "color": m.color} if m.type == "tok" else m))
            for n in domain(inbox)}


EWD998Chan = instance("EWD998Chan", active=Node2Nat(active), color=Node2Nat(color), counter=Node2Nat(counter),
                      inbox=Node2Nat(EWD998ChanInbox()))


def EWD998ChanStateConstraint():
    return EWD998Chan.StateConstraint()


def EWD998ChanSpec():
    return EWD998Chan.Spec()


def EWD998Safe():
    return EWD998Chan.TDSafe()


def EWD998Live():
    return EWD998Chan.TDLive()


def View():
    return (active, color, counter, EWD998ChanInbox(), passes)
