"""EWD998 in PlusCal, with a bag of messages to each node, as its translation says it, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd998/EWD998PCal.tla
"""

from Integers import *
from Bags import *

N = Constant()
assume(N in Nat.difference({0}))

Node = range(0, N - 1 + 1)
Initiator = 0

network = Variable()
active = Variable()
color = Variable()
counter = Variable()

vars_ = (network, active, color, counter)
ProcSet = Node


def passMsg(net, from_, oldMsg, to, newMsg):
    return {**net, from_: bag_remove(prior, SetToBag({oldMsg})), to: bag_add(prior, SetToBag({newMsg}))}


def sendMsg(net, to, msg):
    return {**net, to: bag_add(prior, SetToBag({msg}))}


def dropMsg(net, to, msg):
    return {**net, to: bag_remove(prior, SetToBag({msg}))}


def pendingMsgs(net, rcv):
    return domain(net[rcv])


def InitialToken():
    tok = {"type": "tok", "q": 0, "color": "black"}
    return SetToBag({tok})


def Init():
    return (network == {n: InitialToken() if n == Initiator else EmptyBag for n in Node}
            and active in functions(Node, BOOLEAN)
            and color == {self: "black" for self in Node}
            and counter == {self: 0 for self in Node})


def Send(self, to):
    msg = {"type": "pl"}
    return network_next == sendMsg(network, to, msg)


def Pass(self, tok, to, q, c):
    new = {"type": "tok", "q": q, "color": c}
    return network_next == passMsg(network, self, tok, to, new)


def node(self):
    return ((active[self]
             and any(Send(self, to) for to in Node.difference({self}))
             and counter_next == {**counter, self: counter[self] + 1}
             and unchanged(active, color))
            or any(msg.type == "pl"
                   and counter_next == {**counter, self: counter[self] - 1}
                   and active_next == {**active, self: True}
                   and color_next == {**color, self: "black"}
                   and network_next == dropMsg(network, self, msg)
                   for msg in pendingMsgs(network, self))
            or (active_next == {**active, self: False}
                and unchanged(network, color, counter))
            or (self != Initiator
                and any(tok.type == "tok" and not active[self]
                        and Pass(self, tok, self - 1, tok.q + counter[self],
                                 "black" if color[self] == "black" else tok.color)
                        and color_next == {**color, self: "white"}
                        for tok in pendingMsgs(network, self))
                and unchanged(active, counter))
            or (self == Initiator
                and any(tok.type == "tok" and (color[self] == "black" or tok.q + counter[self] != 0
                                               or tok.color == "black")
                        and Pass(self, tok, N - 1, 0, "white")
                        and color_next == {**color, self: "white"}
                        for tok in pendingMsgs(network, self))
                and unchanged(active, counter)))


def Next():
    return any(node(self) for self in Node)


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, node(self)) for self in Node)


def token():
    tpos = choose(i for i in Node if any(m.type == "tok" for m in domain(network[i])))
    tok = choose(m for m in domain(network[tpos]) if m.type == "tok")
    return {"pos": tpos, "q": tok.q, "color": tok.color}


def Payloads(n):
    pl = {"type": "pl"}
    return network[n][pl] if pl in domain(network[n]) else 0


def pending():
    return {n: Payloads(n) for n in Node}


EWD998 = instance("EWD998")


def EWD998Spec():
    return EWD998.Init() and always(step(EWD998.Next(), EWD998.vars_))


def Alias():
    return {"network": network, "active": active, "color": color, "counter": counter,
            "token": token(), "pending": pending()}


def StateConstraint():
    return all(counter[i] < 3 for i in domain(counter))
