"""Safra's termination detection with message channels as sequences, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd998/EWD998Chan.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *

N = Constant()
assume(N in Nat.difference({0}))

Node = range(0, N - 1 + 1)
Color = {"white", "black"}

active = Variable()
color = Variable()
counter = Variable()
inbox = Variable()

vars_ = (active, color, counter, inbox)


def RemoveAt(s, i):
    return concat(SubSeq(s, 1, i - 1), SubSeq(s, i + 1, Len(s)))


def Init():
    return (counter == {i: 0 for i in Node}
            and inbox in {f for f in functions(Node, {(), ({"type": "tok", "q": 0, "color": "black"},)})
                          if Cardinality({i for i in domain(f) if f[i] != ()}) == 1}
            and active in functions(Node, BOOLEAN)
            and color in functions(Node, Color))


def InitiateProbe():
    return (any(inbox[0][j].type == "tok"
                and (inbox[0][j].color == "black"
                     or color[0] == "black"
                     or counter[0] + inbox[0][j].q != 0)
                and inbox_next == {**inbox, N - 1: Append(prior, {"type": "tok", "q": 0, "color": "white"}),
                                   0: RemoveAt(prior, j)}
                for j in range(1, Len(inbox[0]) + 1))
            and color_next == {**color, 0: "white"}
            and unchanged(active, counter))


def PassToken(i):
    def passes_(j):
        tkn = inbox[i][j]
        return inbox_next == {**inbox, i - 1: Append(prior, {**tkn, "q": tkn.q + counter[i],
                                                             "color": "black" if color[i] == "black"
                                                             else tkn.color}),
                              i: RemoveAt(prior, j)}

    return (not active[i]
            and any(inbox[i][j].type == "tok" and passes_(j) for j in range(1, Len(inbox[i]) + 1))
            and color_next == {**color, i: "white"}
            and unchanged(active, counter))


def System():
    return InitiateProbe() or any(PassToken(i) for i in Node.difference({0}))


def SendMsg(i):
    return (active[i]
            and counter_next == {**counter, i: prior + 1}
            and any(inbox_next == {**inbox, j: Append(prior, {"type": "pl"})} for j in Node.difference({i}))
            and unchanged(active, color))


def RecvMsg(i):
    return (counter_next == {**counter, i: prior - 1}
            and color_next == {**color, i: "black"}
            and active_next == {**active, i: True}
            and any(inbox[i][j].type == "pl" and inbox_next == {**inbox, i: RemoveAt(prior, j)}
                    for j in range(1, Len(inbox[i]) + 1))
            and unchanged(()))


def Deactivate(i):
    return (active[i]
            and active_next == {**active, i: False}
            and unchanged(color, inbox, counter))


def Environment():
    return any(SendMsg(i) or RecvMsg(i) or Deactivate(i) for i in Node)


def Next():
    return System() or Environment()


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, System())


def NumberOfMsg(ibx):
    return Len(SelectSeq(ibx, lambda msg: msg.type == "pl"))


def StateConstraint():
    return (all(NumberOfMsg(inbox[i]) < 3 for i in domain(inbox))
            and all(counter[i] <= 3 for i in domain(counter)))


def tpos():
    return choose(i for i in Node if any(inbox[i][j].type == "tok" for j in range(1, Len(inbox[i]) + 1)))


def token():
    idx = choose(i for i in range(1, Len(inbox[tpos()]) + 1) if inbox[tpos()][i].type == "tok")
    return inbox[tpos()][idx]


EWD998 = instance("EWD998", token={"pos": tpos(), "q": token().q, "color": token().color},
                  pending={n: Len(SelectSeq(inbox[n], lambda msg: msg.type == "pl")) for n in Node})


def EWD998Spec():
    return EWD998.Spec()


def TDSafe():
    return EWD998.TDSafe()


def TDLive():
    return EWD998.TDLive()
