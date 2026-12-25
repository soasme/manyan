"""Dijkstra and Scholten's termination detection for diffusing computations, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd687a/EWD687a.tla
"""

from Integers import *

Procs = Constant()
Leader = Constant()
Edges = Constant()


def InEdges(p):
    return {e for e in Edges if e[2] == p}


def OutEdges(p):
    return {e for e in Edges if e[1] == p}


assume(all(e in product(Procs, Procs) and e[1] != e[2] for e in Edges)
       and Leader in Procs
       and InEdges(Leader) == set())

NotAnEdge = ()

active = Variable()
sentUnacked = Variable()
rcvdUnacked = Variable()
upEdge = Variable()
msgs = Variable()
acks = Variable()

vars_ = (active, msgs, acks, sentUnacked, rcvdUnacked, upEdge)


def TypeOK():
    return (active in functions(Procs, BOOLEAN)
            and msgs in functions(Edges, Nat)
            and acks in functions(Edges, Nat)
            and sentUnacked in functions(Edges, Nat)
            and rcvdUnacked in functions(Edges, Nat)
            and upEdge in functions(Procs.difference({Leader}), Edges | {NotAnEdge})
            and all(implies(upEdge[p] != NotAnEdge, upEdge[p][2] == p) for p in Procs.difference({Leader})))


def neutral(p):
    return (not active[p]
            and all(rcvdUnacked[e] == 0 for e in InEdges(p))
            and all(sentUnacked[e] == 0 for e in OutEdges(p)))


def Init():
    return (active == {p: p == Leader for p in Procs}
            and msgs == {e: 0 for e in Edges}
            and acks == {e: 0 for e in Edges}
            and sentUnacked == {e: 0 for e in Edges}
            and rcvdUnacked == {e: 0 for e in Edges}
            and upEdge == {p: NotAnEdge for p in Procs.difference({Leader})})


def SendMsg(p):
    return (active[p]
            and any(sentUnacked_next == {**sentUnacked, e: prior + 1}
                    and msgs_next == {**msgs, e: prior + 1}
                    for e in OutEdges(p))
            and unchanged(active, acks, rcvdUnacked, upEdge))


def RcvAck(p):
    return any(acks[e] > 0
               and acks_next == {**acks, e: prior - 1}
               and sentUnacked_next == {**sentUnacked, e: prior - 1}
               and unchanged(active, msgs, rcvdUnacked, upEdge)
               for e in OutEdges(p))


def SendAck(p):
    return (any(rcvdUnacked[e] > 0
                and implies(e == upEdge[p],
                            rcvdUnacked[e] > 1
                            or (not active[p]
                                and all(rcvdUnacked[d] == 0 for d in InEdges(p).difference({e}))
                                and all(sentUnacked[d] == 0 for d in OutEdges(p))))
                and rcvdUnacked_next == {**rcvdUnacked, e: prior - 1}
                and acks_next == {**acks, e: prior + 1}
                for e in InEdges(p))
            and unchanged(active, msgs, sentUnacked)
            and upEdge_next == ({**upEdge, p: NotAnEdge} if prime(neutral(p)) else upEdge))


def RcvMsg(p):
    return any(msgs[e] > 0
               and msgs_next == {**msgs, e: prior - 1}
               and rcvdUnacked_next == {**rcvdUnacked, e: prior + 1}
               and active_next == {**active, p: True}
               and upEdge_next == ({**upEdge, p: e} if neutral(p) else upEdge)
               and unchanged(acks, sentUnacked)
               for e in InEdges(p))


def Idle(p):
    return (active[p]
            and active_next == {**active, p: False}
            and unchanged(msgs, acks, sentUnacked, rcvdUnacked, upEdge))


def Next():
    return any(SendMsg(p) or SendAck(p) or RcvMsg(p) or RcvAck(p) or Idle(p) for p in Procs)


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, Next())


def CountersConsistent():
    return all(sentUnacked[e] == rcvdUnacked[e] + acks[e] + msgs[e] for e in Edges)


# Transpose and IsTreeWithRoot of the community module Graphs, written out
def Transpose(G):
    return {"edge": {(e[2], e[1]) for e in G.edge}, "node": G.node}


def Reaches(G, seen):
    more = seen | {e[1] for e in G.edge if e[2] in seen}
    return seen if more == seen else Reaches(G, more)


def IsTreeWithRoot(G, r):
    return (all(e[1] != r and all(implies(e[1] == f[1], e == f) for f in G.edge) for e in G.edge)
            and G.edge.issubset(product(G.node, G.node))
            and G.node.issubset(Reaches(G, {r})))


def TreeOver(O):
    return IsTreeWithRoot(O, Leader) and all(not neutral(n) for n in O.node.difference({Leader}))


def TreeWithRoot():
    E = {upEdge[p] for p in domain(upEdge)}.difference({NotAnEdge})
    return TreeOver(Transpose({"edge": E, "node": {e[2] for e in E} | {Leader}}))


def DT1Inv():
    return implies(neutral(Leader), all(neutral(p) for p in Procs.difference({Leader})))


def Terminated():
    return all(not active[p] for p in Procs) and all(msgs[e] == 0 for e in Edges)


def DT2():
    return leads_to(Terminated(), neutral(Leader))
