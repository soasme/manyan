"""TCP's connection states, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/tcp/tcp.tla
"""

from Integers import *
from Sequences import *
from FiniteSets import *

Peers = Constant()
assume(Cardinality(Peers) == 2)

States = {"LISTEN", "CLOSED", "SYN-SENT", "SYN-RECEIVED", "ESTABLISHED",
          "FIN-WAIT-1", "FIN-WAIT-2", "CLOSING", "CLOSE-WAIT", "LAST-ACK",
          "TIME-WAIT"}

tcb = Variable()
connstate = Variable()
network = Variable()
vars_ = (tcb, connstate, network)


# IsPrefix of the community's SequencesExt
def IsPrefix(s, t):
    return Len(s) <= Len(t) and SubSeq(t, 1, Len(s)) == s


def TypeOK():
    return (tcb in functions(Peers, BOOLEAN)
            and connstate in functions(Peers, States)
            and network in functions(Peers, Seq({"SYN", "SYN,ACK", "ACK", "RST", "FIN"} | {"ACKofFIN"})))


def Init():
    return (tcb == {p: False for p in Peers}
            and connstate == {p: "CLOSED" for p in Peers}
            and network == {p: () for p in Peers})


def PASSIVE_OPEN(local, remote):
    return (local != remote
            and connstate[local] == "CLOSED"
            and unchanged(network)
            and connstate_next == {**connstate, local: "LISTEN"}
            and tcb_next == {**tcb, local: True})


def ACTIVE_OPEN(local, remote):
    return (local != remote
            and connstate[local] == "CLOSED"
            and network_next == {**network, remote: Append(prior, "SYN")}
            and connstate_next == {**connstate, local: "SYN-SENT"}
            and tcb_next == {**tcb, local: True})


def CLOSE_SYN_SENT(local, remote):
    return (local != remote
            and connstate[local] == "SYN-SENT"
            and unchanged(network)
            and connstate_next == {**connstate, local: "CLOSED"}
            and tcb_next == {**tcb, local: False})


def CLOSE_SYN_RECEIVED(local, remote):
    return (local != remote
            and connstate[local] == "SYN-RECEIVED"
            and network_next == {**network, remote: Append(prior, "FIN")}
            and connstate_next == {**connstate, local: "FIN-WAIT-1"}
            and unchanged(tcb))


def SEND(local, remote):
    return (local != remote
            and connstate[local] == "LISTEN"
            and network_next == {**network, remote: Append(prior, "SYN")}
            and connstate_next == {**connstate, local: "SYN-SENT"}
            and unchanged(tcb))


def CLOSE_LISTEN(local, remote):
    return (local != remote
            and connstate[local] == "LISTEN"
            and unchanged(network)
            and connstate_next == {**connstate, local: "CLOSED"}
            and tcb_next == {**tcb, local: False})


def CLOSE_ESTABLISHED(local, remote):
    return (local != remote
            and connstate[local] == "ESTABLISHED"
            and network_next == {**network, remote: Append(prior, "FIN")}
            and connstate_next == {**connstate, local: "FIN-WAIT-1"}
            and unchanged(tcb))


def CLOSE_CLOSE_WAIT(local, remote):
    return (local != remote
            and connstate[local] == "CLOSE-WAIT"
            and network_next == {**network, remote: Append(prior, "FIN")}
            and connstate_next == {**connstate, local: "LAST-ACK"}
            and unchanged(tcb))


def User():
    return any(ACTIVE_OPEN(local, remote) or PASSIVE_OPEN(local, remote) or CLOSE_SYN_SENT(local, remote) or CLOSE_SYN_RECEIVED(local, remote) or CLOSE_LISTEN(local, remote) or CLOSE_ESTABLISHED(local, remote) or CLOSE_CLOSE_WAIT(local, remote) or SEND(local, remote)
               for local in Peers for remote in Peers)


def SynSent(local, remote):
    return (local != remote
            and connstate[local] == "SYN-SENT"
            and unchanged(tcb)
            and ((IsPrefix(("SYN",), network[local])
                     and network_next == {**network, remote: Append(prior, "SYN,ACK"), local: Tail(network[local])}
                     and connstate_next == {**connstate, local: "SYN-RECEIVED"})
                 or (IsPrefix(("SYN,ACK",), network[local])
                     and network_next == {**network, remote: Append(prior, "ACK"), local: Tail(network[local])}
                     and connstate_next == {**connstate, local: "ESTABLISHED"})))


def SynReceived(local, remote):
    return (local != remote
            and connstate[local] == "SYN-RECEIVED"
            and unchanged(tcb)
            and ((IsPrefix(("RST",), network[local])
                     and network_next == {**network, local: Tail(network[local])}
                     and connstate_next == {**connstate, local: "LISTEN"})
                 or (IsPrefix(("ACK",), network[local])
                     and network_next == {**network, local: Tail(network[local])}
                     and connstate_next == {**connstate, local: "ESTABLISHED"})))


def Listen(local, remote):
    return (local != remote
            and connstate[local] == "LISTEN"
            and unchanged(tcb)
            and (IsPrefix(("SYN",), network[local])
                     and network_next == {**network, remote: Append(prior, "SYN,ACK"), local: Tail(network[local])}
                     and connstate_next == {**connstate, local: "SYN-RECEIVED"}))


def Established(local, remote):
    return (local != remote
            and connstate[local] == "ESTABLISHED"
            and unchanged(tcb)
            and IsPrefix(("FIN",), network[local])
            and network_next == {**network, remote: Append(prior, "ACKofFIN"), local: Tail(network[local])}
            and connstate_next == {**connstate, local: "CLOSE-WAIT"})


def FinWait1(local, remote):
    return (local != remote
            and connstate[local] == "FIN-WAIT-1"
            and unchanged(tcb)
            and ((IsPrefix(("FIN",), network[local])
                     and network_next == {**network, remote: Append(prior, "ACKofFIN"), local: Tail(network[local])}
                     and connstate_next == {**connstate, local: "CLOSING"})
                 or (IsPrefix(("ACKofFIN",), network[local])
                     and network_next == {**network, local: Tail(network[local])}
                     and connstate_next == {**connstate, local: "FIN-WAIT-2"})))


def FinWait2(local, remote):
    return (local != remote
            and connstate[local] == "FIN-WAIT-2"
            and unchanged(tcb)
            and IsPrefix(("FIN",), network[local])
            and network_next == {**network, remote: Append(prior, "ACKofFIN"), local: Tail(network[local])}
            and connstate_next == {**connstate, local: "TIME-WAIT"})


def Closing(local, remote):
    return (local != remote
            and connstate[local] == "CLOSING"
            and unchanged(tcb)
            and IsPrefix(("ACKofFIN",), network[local])
            and network_next == {**network, local: Tail(network[local])}
            and connstate_next == {**connstate, local: "TIME-WAIT"})


def LastAck(local, remote):
    return (local != remote
            and connstate[local] == "LAST-ACK"
            and unchanged(tcb)
            and IsPrefix(("ACKofFIN",), network[local])
            and network_next == {**network, local: Tail(network[local])}
            and connstate_next == {**connstate, local: "CLOSED"})


def TimeWait(local, remote):
    return (local != remote
            and connstate[local] == "TIME-WAIT"
            and tcb[local]
            and unchanged(network)
            and connstate_next == {**connstate, local: "CLOSED"}
            and tcb_next == {**tcb, local: False})


def Note2(local, remote):
    return (local != remote
            and connstate[local] == "FIN-WAIT-1"
            and unchanged(tcb)
            and IsPrefix(("FIN", "ACKofFIN",), network[local])
            and network_next == {**network, remote: Append(prior, "ACKofFIN"),
                             local: SubSeq(network[local], 3, Len(network[local]))}
            and connstate_next == {**connstate, local: "TIME-WAIT"})


def System():
    return any(SynSent(local, remote) or SynReceived(local, remote) or Listen(local, remote) or Established(local, remote) or FinWait1(local, remote) or FinWait2(local, remote) or Closing(local, remote) or LastAck(local, remote) or TimeWait(local, remote) or Note2(local, remote)
               for local in Peers for remote in Peers)


def Note3(local, remote):
    return (local != remote
            and unchanged(tcb)
            and (tcb[local]
                 and network_next == {**network, remote: Append(prior, "RST")}
                 and connstate_next == {**connstate, local: "TIME-WAIT"}
                 or IsPrefix(("RST",), network[local])
                 and network_next == {**network, local: Tail(network[local])}
                 and (connstate_next == {**connstate, local: "LISTEN"}
                      or connstate_next == {**connstate, local: "CLOSED"})))


def Reset():
    return any(Note3(local, remote) for local in Peers for remote in Peers)


def Next():
    return System() or Reset() or User()


def Spec():
    return (Init()
            and always(step(Next(), vars_))
            and WF(vars_, System())
            and WF(vars_, any(CLOSE_SYN_SENT(local, remote) for local in Peers for remote in Peers)))


def Inv():
    return all(equiv(connstate[local] == "ESTABLISHED", connstate[remote] == "ESTABLISHED")
               for local in {p for p in Peers if network[p] == ()}
               for remote in {p for p in Peers if network[p] == ()})


def Prop():
    return all(leads_to(connstate[p] == "SYN-SENT", connstate[p] in {"ESTABLISHED", "LISTEN", "CLOSED"})
               for p in Peers)
