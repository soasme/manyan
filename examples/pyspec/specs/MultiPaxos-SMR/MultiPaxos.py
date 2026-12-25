"""MultiPaxos state machine replication, the translation of its PlusCal, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/MultiPaxos-SMR/MultiPaxos.tla
"""

from FiniteSets import *
from Sequences import *
from Integers import *
from TLC import *

Replicas = Constant()
Writes = Constant()
Reads = Constant()
MaxBallot = Constant()

assume(IsFiniteSet(Replicas) and Cardinality(Replicas) >= 1
       and IsFiniteSet(Writes) and Cardinality(Writes) >= 1 and "nil" not in Writes
       and IsFiniteSet(Reads) and Cardinality(Reads) >= 0 and "nil" not in Writes
       and MaxBallot in Nat and MaxBallot >= 2)

Commands = Writes | Reads

NumCommands = Cardinality(Commands)


def Range(seq):
    return {seq[i] for i in range(1, Len(seq) + 1)}


ClientEvents = records(type={"Req"}, cmd=Commands) | records(type={"Ack"}, cmd=Commands, val={"nil"} | Writes)


def ReqEvent(c):
    return {"type": "Req", "cmd": c}


def AckEvent(c, v):
    return {"type": "Ack", "cmd": c, "val": v}


# any sequence of the writes, then of the reads: all other orders are symmetric or less useful
InitPending = concat(choose(ws for ws in functions(range(1, Cardinality(Writes) + 1), Writes) if Range(ws) == Writes),
                     choose(rs for rs in functions(range(1, Cardinality(Reads) + 1), Reads) if Range(rs) == Reads))

MajorityNum = (Cardinality(Replicas) // 2) + 1

Ballots = range(1, MaxBallot + 1)

Slots = range(1, NumCommands + 1)

Statuses = {"Preparing", "Accepting", "Committed"}

InstStates = records(status={"Empty"} | Statuses, cmd={"nil"} | Commands,
                     voted=records(bal={0} | Ballots, cmd={"nil"} | Commands))

NullInst = {"status": "Empty", "cmd": "nil", "voted": {"bal": 0, "cmd": "nil"}}

NodeStates = records(leader={"none"} | Replicas, kvalue={"nil"} | Writes, commitUpTo={0} | Slots,
                     balPrepared={0} | Ballots, balMaxKnown={0} | Ballots, insts=functions(Slots, InstStates))

NullNode = {"leader": "none", "kvalue": "nil", "commitUpTo": 0, "balPrepared": 0, "balMaxKnown": 0,
            "insts": {s: NullInst for s in Slots}}


def FirstEmptySlot(insts):
    return choose(s for s in Slots
                  if insts[s].status == "Empty" and all(insts[t].status != "Empty" for t in range(1, s)))


PrepareMsgs = records(type={"Prepare"}, src=Replicas, bal=Ballots)


def PrepareMsg(r, b):
    return {"type": "Prepare", "src": r, "bal": b}


InstsVotes = functions(Slots, records(bal={0} | Ballots, cmd={"nil"} | Commands))


def VotesByNode(n):
    return {s: n.insts[s].voted for s in Slots}


PrepareReplyMsgs = records(type={"PrepareReply"}, src=Replicas, bal=Ballots, votes=InstsVotes)


def PrepareReplyMsg(r, b, iv):
    return {"type": "PrepareReply", "src": r, "bal": b, "votes": iv}


def PeakVotedCmd(prs, s):
    return ("nil" if all(pr.votes[s].bal == 0 for pr in prs) else
            choose(bc for bc in product(Ballots, Commands)
                   if any(pr.votes[s].bal == bc[1] and pr.votes[s].cmd == bc[2] for pr in prs)
                   and all(pr.votes[s].bal <= bc[1] for pr in prs))[2])


AcceptMsgs = records(type={"Accept"}, src=Replicas, bal=Ballots, slot=Slots, cmd=Commands)


def AcceptMsg(r, b, s, c):
    return {"type": "Accept", "src": r, "bal": b, "slot": s, "cmd": c}


AcceptReplyMsgs = records(type={"AcceptReply"}, src=Replicas, bal=Ballots, slot=Slots)


def AcceptReplyMsg(r, b, s):
    return {"type": "AcceptReply", "src": r, "bal": b, "slot": s}


CommitNoticeMsgs = records(type={"CommitNotice"}, upto=Slots)


def CommitNoticeMsg(u):
    return {"type": "CommitNotice", "upto": u}


Messages = PrepareMsgs | PrepareReplyMsgs | AcceptMsgs | AcceptReplyMsgs | CommitNoticeMsgs

msgs = Variable()
node = Variable()
pending = Variable()
observed = Variable()
pc = Variable()


def UnseenPending(insts):
    def filter_(c):
        return c not in {insts[s].cmd for s in Slots}

    return SelectSeq(pending, filter_)


def RemovePending(cmd):
    def filter_(c):
        return c != cmd

    return SelectSeq(pending, filter_)


def reqsMade():
    return {e.cmd for e in {e for e in Range(observed) if e.type == "Req"}}


def acksRecv():
    return {e.cmd for e in {e for e in Range(observed) if e.type == "Ack"}}


def terminated():
    return (Len(pending) == 0
            and Cardinality(reqsMade()) == NumCommands
            and Cardinality(acksRecv()) == NumCommands)


vars_ = (msgs, node, pending, observed, pc)

ProcSet = Replicas


def Init():
    return (msgs == set()
            and node == {r: NullNode for r in Replicas}
            and pending == InitPending
            and observed == ()
            and pc == {self: "rloop" for self in ProcSet})


# the instances being accepted go back to preparing under a new leader
def Repreparing(insts):
    return {s: {**insts[s], "status": "Preparing" if prior == "Accepting" else prior} for s in Slots}


def BecomeLeader(self):
    return (node[self].leader != self
            and any(b > node[self].balMaxKnown
                    and not any(m.type == "Prepare" and m.bal == b for m in msgs)
                    and node_next == {**node, self: {**prior, "leader": self, "balPrepared": 0, "balMaxKnown": b,
                                                     "insts": Repreparing(node[self].insts)}}
                    and msgs_next == msgs | {PrepareMsg(self, b),
                                             PrepareReplyMsg(self, b, VotesByNode(node_next[self]))}
                    for b in Ballots)
            and unchanged(pending, observed))


def HandlePrepare(self):
    return (any(m.type == "Prepare"
                and m.bal > node[self].balMaxKnown
                and node_next == {**node, self: {**prior, "leader": m.src, "balMaxKnown": m.bal,
                                                 "insts": Repreparing(node[self].insts)}}
                and msgs_next == msgs | {PrepareReplyMsg(self, m.bal, VotesByNode(node_next[self]))}
                for m in msgs)
            and unchanged(pending, observed))


def HandlePrepareReplies(self):
    prs = {m for m in msgs if m.type == "PrepareReply" and m.bal == node[self].balMaxKnown}
    return (node[self].leader == self
            and node[self].balPrepared == 0
            and Cardinality(prs) >= MajorityNum
            and node_next == {**node, self: {
                **prior, "balPrepared": node[self].balMaxKnown,
                "insts": {s: {**node[self].insts[s],
                              "status": ("Accepting" if prior == "Preparing"
                                         or (prior == "Empty" and PeakVotedCmd(prs, s) != "nil") else prior),
                              "cmd": PeakVotedCmd(prs, s)}
                          for s in Slots}}}
            and msgs_next == msgs | {AcceptMsg(self, node_next[self].balPrepared, s, node_next[self].insts[s].cmd)
                                     for s in {s for s in Slots if node_next[self].insts[s].status == "Accepting"}}
            and unchanged(pending, observed))


def Propose(self):
    s = FirstEmptySlot(node[self].insts)
    c = Head(UnseenPending(node[self].insts))
    return (node[self].leader == self
            and node[self].balPrepared == node[self].balMaxKnown
            and any(node[self].insts[t].status == "Empty" for t in Slots)
            and Len(UnseenPending(node[self].insts)) > 0
            and node_next == {**node, self: {**prior, "insts": {**prior, s: {
                **prior, "status": "Accepting", "cmd": c,
                "voted": {**prior, "bal": node[self].balPrepared, "cmd": c}}}}}
            and msgs_next == msgs | {AcceptMsg(self, node_next[self].balPrepared, s, c),
                                     AcceptReplyMsg(self, node_next[self].balPrepared, s)}
            and (observed_next == Append(observed, ReqEvent(c)) if ReqEvent(c) not in Range(observed)
                 else unchanged(observed))
            and unchanged(pending))


def HandleAccept(self):
    return (any(m.type == "Accept"
                and m.bal >= node[self].balMaxKnown
                and m.bal > node[self].insts[m.slot].voted.bal
                and node_next == {**node, self: {**prior, "leader": m.src, "balMaxKnown": m.bal,
                                                 "insts": {**prior, m.slot: {
                                                     **prior, "status": "Accepting", "cmd": m.cmd,
                                                     "voted": {**prior, "bal": m.bal, "cmd": m.cmd}}}}}
                and msgs_next == msgs | {AcceptReplyMsg(self, m.bal, m.slot)}
                for m in msgs)
            and unchanged(pending, observed))


def Committed(self, s, c):
    return node_next == {**node, self: {**prior, "insts": {**prior, s: {**prior, "status": "Committed"}},
                                        "commitUpTo": s, "kvalue": c if c in Writes else prior}}


def HandleAcceptReplies(self):
    s = node[self].commitUpTo + 1
    c = node[self].insts[s].cmd
    v = node[self].kvalue
    ars = {m for m in msgs if m.type == "AcceptReply" and m.slot == s and m.bal == node[self].balPrepared}
    return (node[self].leader == self
            and node[self].balPrepared == node[self].balMaxKnown
            and node[self].commitUpTo < NumCommands
            and node[self].insts[node[self].commitUpTo + 1].status == "Accepting"
            and Cardinality(ars) >= MajorityNum
            and Committed(self, s, c)
            and (observed_next == Append(observed, AckEvent(c, v)) if AckEvent(c, v) not in Range(observed)
                 else unchanged(observed))
            and pending_next == RemovePending(c)
            and msgs_next == msgs | {CommitNoticeMsg(s)})


def HandleCommitNotice(self):
    s = node[self].commitUpTo + 1
    c = node[self].insts[s].cmd
    return (node[self].leader != self
            and node[self].commitUpTo < NumCommands
            and node[self].insts[node[self].commitUpTo + 1].status == "Accepting"
            and any(m.type == "CommitNotice" and m.upto == s and Committed(self, s, c) for m in msgs)
            and unchanged(msgs, pending, observed))


def rloop(self):
    return (pc[self] == "rloop"
            and ((BecomeLeader(self)
                  or HandlePrepare(self)
                  or HandlePrepareReplies(self)
                  or Propose(self)
                  or HandleAccept(self)
                  or HandleAcceptReplies(self)
                  or HandleCommitNotice(self))
                 and pc_next == {**pc, self: "rloop"}
                 if not terminated() else
                 pc_next == {**pc, self: "Done"} and unchanged(msgs, node, pending, observed)))


def Replica(self):
    return rloop(self)


def Terminating():
    return all(pc[self] == "Done" for self in ProcSet) and unchanged(vars_)


def Next():
    return any(Replica(self) for self in Replicas) or Terminating()


def Spec():
    return Init() and always(step(Next(), vars_))


def Termination():
    return eventually(all(pc[self] == "Done" for self in ProcSet))
