"""Gray and Lamport's Paxos Commit, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/transaction_commit/PaxosCommit.tla
"""

from Integers import *


def Max(T):
    n = choose(n for n in T)
    return -1 if T == set() else (n if n >= Max(T.difference({n})) else Max(T.difference({n})))


def Maximum(S):
    return Max(S)


RM = Constant()
Acceptor = Constant()
Majority = Constant()
Ballot = Constant()

assume(Ballot.issubset(Nat)
       and 0 in Ballot
       and Majority.issubset(subsets(Acceptor))
       and all(MS1 & MS2 != set() for MS1 in Majority for MS2 in Majority))

Message = (records(type={"phase1a"}, ins=RM, bal=Ballot.difference({0}))
           | records(type={"phase1b"}, ins=RM, mbal=Ballot, bal=Ballot | {-1},
                     val={"prepared", "aborted", "none"}, acc=Acceptor)
           | records(type={"phase2a"}, ins=RM, bal=Ballot, val={"prepared", "aborted"})
           | records(type={"phase2b"}, acc=Acceptor, ins=RM, bal=Ballot, val={"prepared", "aborted"})
           | records(type={"Commit", "Abort"}))

rmState = Variable()
aState = Variable()
msgs = Variable()


def PCTypeOK():
    return (rmState in functions(RM, {"working", "prepared", "committed", "aborted"})
            and aState in functions(RM, functions(Acceptor, records(mbal=Ballot, bal=Ballot | {-1},
                                                                    val={"prepared", "aborted", "none"})))
            and msgs in subsets(Message))


def PCInit():
    return (rmState == {rm: "working" for rm in RM}
            and aState == {ins: {ac: {"mbal": 0, "bal": -1, "val": "none"} for ac in Acceptor} for ins in RM}
            and msgs == set())


def Send(m):
    return msgs_next == msgs | {m}


def RMPrepare(rm):
    return (rmState[rm] == "working"
            and rmState_next == {**rmState, rm: "prepared"}
            and Send({"type": "phase2a", "ins": rm, "bal": 0, "val": "prepared"})
            and unchanged(aState))


def RMChooseToAbort(rm):
    return (rmState[rm] == "working"
            and rmState_next == {**rmState, rm: "aborted"}
            and Send({"type": "phase2a", "ins": rm, "bal": 0, "val": "aborted"})
            and unchanged(aState))


def RMRcvCommitMsg(rm):
    return ({"type": "Commit"} in msgs
            and rmState_next == {**rmState, rm: "committed"}
            and unchanged(aState, msgs))


def RMRcvAbortMsg(rm):
    return ({"type": "Abort"} in msgs
            and rmState_next == {**rmState, rm: "aborted"}
            and unchanged(aState, msgs))


def Phase1a(bal, rm):
    return Send({"type": "phase1a", "ins": rm, "bal": bal}) and unchanged(rmState, aState)


def Propose(bal, rm, MS):
    mset = {m for m in msgs if m.type == "phase1b" and m.ins == rm and m.mbal == bal and m.acc in MS}
    maxbal = Maximum({m.bal for m in mset})
    val = "aborted" if maxbal == -1 else choose(m for m in mset if m.bal == maxbal).val
    return (all(any(m.acc == ac for m in mset) for ac in MS)
            and Send({"type": "phase2a", "ins": rm, "bal": bal, "val": val}))


def Phase2a(bal, rm):
    return (not any(m.type == "phase2a" and m.bal == bal and m.ins == rm for m in msgs)
            and any(Propose(bal, rm, MS) for MS in Majority)
            and unchanged(rmState, aState))


def Decided(rm, v):
    return any(all({"type": "phase2b", "ins": rm, "bal": b, "val": v, "acc": ac} in msgs for ac in MS)
               for b in Ballot for MS in Majority)


def Decide():
    return (((all(Decided(rm, "prepared") for rm in RM) and Send({"type": "Commit"}))
             or (any(Decided(rm, "aborted") for rm in RM) and Send({"type": "Abort"})))
            and unchanged(rmState, aState))


def Promise(acc, m):
    return (m.type == "phase1a"
            and aState[m.ins][acc].mbal < m.bal
            and aState_next == {**aState, m.ins: {**prior, acc: {**prior, "mbal": m.bal}}}
            and Send({"type": "phase1b", "ins": m.ins, "mbal": m.bal, "bal": aState[m.ins][acc].bal,
                      "val": aState[m.ins][acc].val, "acc": acc})
            and unchanged(rmState))


def Phase1b(acc):
    return any(Promise(acc, m) for m in msgs)


def Accept(acc, m):
    return (m.type == "phase2a"
            and aState[m.ins][acc].mbal <= m.bal
            and aState_next == {**aState, m.ins: {**prior, acc: {**prior, "mbal": m.bal, "bal": m.bal,
                                                                 "val": m.val}}}
            and Send({"type": "phase2b", "ins": m.ins, "bal": m.bal, "val": m.val, "acc": acc}))


def Phase2b(acc):
    return any(Accept(acc, m) for m in msgs) and unchanged(rmState)


def PCNext():
    return (any(RMPrepare(rm) or RMChooseToAbort(rm) or RMRcvCommitMsg(rm) or RMRcvAbortMsg(rm) for rm in RM)
            or any(Phase1a(bal, rm) or Phase2a(bal, rm) for bal in Ballot.difference({0}) for rm in RM)
            or Decide()
            or any(Phase1b(acc) or Phase2b(acc) for acc in Acceptor))


def PCSpec():
    return PCInit() and always(step(PCNext(), (rmState, aState, msgs)))
