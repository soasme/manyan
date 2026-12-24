"""Lamport's mutual exclusion by timestamped requests, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/lamport_mutex/LamportMutex.tla
"""

from Naturals import *
from Sequences import *

N = Constant()
maxClock = Constant()
assume(N in Nat)
assume(maxClock in Nat)

Proc = range(1, N + 1)
Clock = Nat.difference({0})

clock = Variable()  # the local clock of each process
req = Variable()  # the requests each process knows of
ack = Variable()  # the processes that acknowledged a request
network = Variable()  # a queue between each two processes
crit = Variable()  # the processes in the critical section


def ReqMessage(c):
    return {"type": "req", "clock": c}


AckMessage = {"type": "ack", "clock": 0}

RelMessage = {"type": "rel", "clock": 0}

Message = {AckMessage, RelMessage} | {ReqMessage(c) for c in Clock}


def TypeOK():
    return (clock in functions(Proc, Clock)
            and req in functions(Proc, functions(Proc, Nat))
            and ack in functions(Proc, subsets(Proc))
            and network in functions(Proc, functions(Proc, Seq(Message)))
            and crit in subsets(Proc))


def Init():
    return (clock == {p: 1 for p in Proc}
            and req == {p: {q: 0 for q in Proc} for p in Proc}
            and ack == {p: set() for p in Proc}
            and network == {p: {q: () for q in Proc} for p in Proc}
            and crit == set())


def beats(p, q):
    return (req[p][q] == 0
            or req[p][p] < req[p][q]
            or (req[p][p] == req[p][q] and p < q))


def Broadcast(s, m):
    return {r: network[s][r] if s == r else Append(network[s][r], m) for r in Proc}


def Request(p):
    return (req[p][p] == 0
            and req_next == {**req, p: {**prior, p: clock[p]}}
            and network_next == {**network, p: Broadcast(p, ReqMessage(clock[p]))}
            and ack_next == {**ack, p: {p}}
            and unchanged(clock, crit))


def Accept(p, q):
    m = Head(network[q][p])
    c = m.clock
    return (m.type == "req"
            and req_next == {**req, p: {**prior, q: c}}
            and clock_next == {**clock, p: c + 1 if c > clock[p] else prior + 1}
            and network_next == {**network, q: {**prior, p: Tail(prior)}, p: {**prior, q: Append(prior, AckMessage)}}
            and unchanged(ack, crit))


def ReceiveRequest(p, q):
    return network[q][p] != () and Accept(p, q)


def ReceiveAck(p, q):
    return (network[q][p] != ()
            and Head(network[q][p]).type == "ack"
            and ack_next == {**ack, p: prior | {q}}
            and network_next == {**network, q: {**prior, p: Tail(prior)}}
            and unchanged(clock, req, crit))


def Enter(p):
    return (ack[p] == Proc
            and all(beats(p, q) for q in Proc.difference({p}))
            and crit_next == crit | {p}
            and unchanged(clock, req, ack, network))


def Exit(p):
    return (p in crit
            and crit_next == crit.difference({p})
            and network_next == {**network, p: Broadcast(p, RelMessage)}
            and req_next == {**req, p: {**prior, p: 0}}
            and ack_next == {**ack, p: set()}
            and unchanged(clock))


def ReceiveRelease(p, q):
    return (network[q][p] != ()
            and Head(network[q][p]).type == "rel"
            and req_next == {**req, p: {**prior, q: 0}}
            and network_next == {**network, q: {**prior, p: Tail(prior)}}
            and unchanged(clock, ack, crit))


def Next():
    return (any(Request(p) or Enter(p) or Exit(p) for p in Proc)
            or any(ReceiveRequest(p, q) or ReceiveAck(p, q) or ReceiveRelease(p, q)
                   for p in Proc for q in Proc.difference({p})))


vars_ = (req, network, clock, ack, crit)


def Spec():
    return Init() and always(step(Next(), vars_))


def ClockConstraint():
    return all(clock[p] <= maxClock for p in Proc)


def BoundedNetwork():
    return all(Len(network[p][q]) <= 3 for p in Proc for q in Proc)


def Mutex():
    return all(p == q for p in crit for q in crit)
