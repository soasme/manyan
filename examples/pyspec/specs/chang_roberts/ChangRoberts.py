"""The leader election of Chang and Roberts on a ring, from tlaplus/Examples, ported from the
TLA+ of its PlusCal translation:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/chang_roberts/ChangRoberts.tla
"""

from Naturals import *
from Sequences import *

N = Constant()  # the number of nodes
Id = Constant()  # Id[i] is node i's identity; the smallest is elected

Node = range(1, N + 1)

assume(N in Nat.difference({0})
       and Id in Seq(Nat)
       and Len(Id) == N
       and all(implies(m != n, Id[m] != Id[n]) for m in Node for n in Node))


def succ(n):
    return 1 if n == N else n + 1


msgs = Variable()  # msgs[n]: the messages waiting for node n
pc = Variable()
initiator = Variable()
state = Variable()

vars_ = (msgs, pc, initiator, state)

ProcSet = Node


def Init():
    return (msgs == {n: set() for n in Node}
            and initiator in functions(Node, BOOLEAN)
            and state == {self: "cand" if initiator[self] else "lost" for self in Node}
            and pc == {self: "n0" for self in ProcSet})


# an initiator sends its own ID to its neighbour
def n0(self):
    return (pc[self] == "n0"
            and (msgs_next == {**msgs, succ(self): prior | {Id[self]}} if initiator[self]
                 else True and msgs_next == msgs)
            and pc_next == {**pc, self: "n1"}
            and unchanged(initiator, state))


def handle(self, id, _msgs):
    # a node that lost forwards the message
    return ((msgs_next == {**_msgs, succ(self): prior | {id}} and state_next == state)
            if state[self] == "lost" else
            # a smaller ID: record the loss and forward it
            ((state_next == {**state, self: "lost"}
              and msgs_next == {**_msgs, succ(self): prior | {id}})
             if id < Id[self] else
             # do not forward it; if it is the node's own, it wins
             (msgs_next == _msgs
              and (state_next == {**state, self: "won"} if id == Id[self]
                   else True and state_next == state))))


def n1(self):
    return (pc[self] == "n1"
            and any(handle(self, id, {**msgs, self: prior.difference({id})}) for id in msgs[self])
            and pc_next == {**pc, self: "n1"}
            and unchanged(initiator))


def node(self):
    return n0(self) or n1(self)


# allow infinite stuttering to prevent deadlock on termination
def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(msgs, pc, initiator, state)


def Next():
    return any(node(self) for self in Node) or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_)) and all(WF(vars_, node(self)) for self in Node)


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))


def TypeOK():
    return (pc in functions(Node, {"n0", "n1", "Done"})
            and msgs in functions(Node, subsets({Id[n] for n in Node}))
            and initiator in functions(Node, BOOLEAN)
            and state in functions(Node, {"cand", "lost", "won"}))


# the winner is the initiator with the smallest ID, and all others know they lost
def Correctness():
    return all(implies(state[n] == "won",
                       initiator[n]
                       and all(state[m] == "lost" and implies(initiator[m], Id[m] > Id[n])
                               for m in Node.difference({n})))
               for n in Node)


def Liveness():
    return implies(any(state[n] == "cand" for n in Node), eventually(any(state[n] == "won" for n in Node)))
