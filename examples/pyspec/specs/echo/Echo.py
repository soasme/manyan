"""The Echo algorithm, which grows a spanning tree from one initiator, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/echo/Echo.tla
"""

from Naturals import *
from FiniteSets import *
from Relation import *
from TLC import *

Node = Constant()
initiator = Constant()
R = Constant()

assume(initiator in Node
       and R in functions(product(Node, Node), BOOLEAN)
       and IsIrreflexive(R, Node)
       and IsSymmetric(R, Node)
       and IsConnected(R, Node))

NoNode = choose(lambda x: x not in Node)


def neighbors(n):
    return {m for m in Node if R[m, n]}


inbox = Variable()
pc = Variable()


def send(net, p, q, knd):
    return {**net, q: prior | {{"kind": knd, "sndr": p}}}


def receive(net, p, msg):
    return {**net, p: prior.difference({msg})}


def multicast(net, p, dest, knd):
    return {m: net[m] | {{"kind": knd, "sndr": p}} if m in dest else net[m] for m in Node}


parent = Variable()
children = Variable()
rcvd = Variable()
nbrs = Variable()

vars_ = (inbox, pc, parent, children, rcvd, nbrs)

ProcSet = Node


def Init():
    return (inbox == {n: set() for n in Node}
            and parent == {self: NoNode for self in Node}
            and children == {self: set() for self in Node}
            and rcvd == {self: 0 for self in Node}
            and nbrs == {self: neighbors(self) for self in Node}
            and pc == {self: "n0" for self in ProcSet})


def n0(self):
    return (pc[self] == "n0"
            and (inbox_next == multicast(inbox, self, nbrs[self], "m") if self == initiator else
                 True and inbox_next == inbox)
            and pc_next == {**pc, self: "n1"}
            and unchanged(parent, children, rcvd, nbrs))


def Receive(self, msg, net):
    return (rcvd_next == {**rcvd, self: rcvd[self] + 1}
            and ((Assert(msg.kind == "m", "Failure of assertion at line 55, column 16.")
                  and parent_next == {**parent, self: msg.sndr}
                  and inbox_next == multicast(net, self, nbrs[self].difference({msg.sndr}), "m"))
                 if self != initiator and rcvd_next[self] == 1 else
                 (inbox_next == net and unchanged(parent)))
            and (children_next == {**children, self: children[self] | {msg.sndr}} if msg.kind == "c" else
                 True and unchanged(children)))


def n1(self):
    return (pc[self] == "n1"
            and ((any(Receive(self, msg, receive(inbox, self, msg)) for msg in inbox[self])
                  and pc_next == {**pc, self: "n1"})
                 if rcvd[self] < Cardinality(nbrs[self]) else
                 (pc_next == {**pc, self: "n2"} and unchanged(inbox, parent, children, rcvd)))
            and nbrs_next == nbrs)


def n2(self):
    return (pc[self] == "n2"
            and ((Assert(parent[self] in nbrs[self], "Failure of assertion at line 70, column 10.")
                  and inbox_next == send(inbox, self, parent[self], "c"))
                 if self != initiator else
                 True and inbox_next == inbox)
            and pc_next == {**pc, self: "Done"}
            and unchanged(parent, children, rcvd, nbrs))


def node(self):
    return n0(self) or n1(self) or n2(self)


def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(inbox, pc, parent, children, rcvd, nbrs)


def Next():
    return any(node(self) for self in Node) or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_))


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))


def TypeOK():
    return (parent in functions(Node, Node | {NoNode})
            and children in functions(Node, subsets(Node))
            and rcvd in functions(Node, Nat)
            and nbrs in functions(Node, subsets(Node))
            and all(nbrs[n] == neighbors(n) and rcvd[n] <= Cardinality(nbrs[n]) for n in Node)
            and inbox in functions(Node, subsets(records(kind={"m", "c"}, sndr=Node)))
            and all(msg.sndr in nbrs[n] for n in Node for msg in inbox[n]))


def InitiatorNoParent():
    return parent[initiator] == NoNode


def ParentIsNeighbor():
    return all(parent[n] in neighbors(n) | {NoNode} for n in Node)


def ParentChild():
    return all(implies(n in children[m], m == parent[n])
               and implies(m == parent[n] and pc[m] == "Done", n in children[m])
               for m in Node for n in Node)


IsParent = {(m, n): n == parent[m] for m in Node for n in Node}

IsAncestor = TransitiveClosure(IsParent, Node)


def AncestorProperties():
    anc = IsAncestor
    return implies(all(pc[n] == "Done" for n in Node),
                   all(anc[n, initiator] for n in Node.difference({initiator}))
                   and IsIrreflexive(anc, Node))
