"""The Paxos consensus algorithm, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/PaxosHowToWinATuringAward/Paxos.tla
"""

from Integers import *

Value = Constant()
Acceptor = Constant()
Quorum = Constant()

assume(all(Q.issubset(Acceptor) for Q in Quorum)
       and all(Q1 & Q2 != set() for Q1 in Quorum for Q2 in Quorum))

Ballot = Nat
None_ = choose(lambda v: v not in Ballot)
Message = (records(type={"1a"}, bal=Ballot)
           | records(type={"1b"}, acc=Acceptor, bal=Ballot, mbal=Ballot | {-1}, mval=Value | {None_})
           | records(type={"2a"}, bal=Ballot, val=Value)
           | records(type={"2b"}, acc=Acceptor, bal=Ballot, val=Value))

maxBal = Variable()
maxVBal = Variable()
maxVal = Variable()
msgs = Variable()
vars_ = (maxBal, maxVBal, maxVal, msgs)


def TypeOK():
    return (maxBal in functions(Acceptor, Ballot | {-1})
            and maxVBal in functions(Acceptor, Ballot | {-1})
            and maxVal in functions(Acceptor, Value | {None_})
            and msgs.issubset(Message))


def Init():
    return (maxBal == {a: -1 for a in Acceptor}
            and maxVBal == {a: -1 for a in Acceptor}
            and maxVal == {a: None_ for a in Acceptor}
            and msgs == set())


def Send(m):
    return msgs_next == msgs | {m}


def Phase1a(b):
    return Send({"type": "1a", "bal": b}) and unchanged(maxBal, maxVBal, maxVal)


def Promise(a, m):
    return (m.type == "1a"
            and m.bal > maxBal[a]
            and maxBal_next == {**maxBal, a: m.bal}
            and Send({"type": "1b", "acc": a, "bal": m.bal, "mbal": maxVBal[a], "mval": maxVal[a]}))


def Phase1b(a):
    return any(Promise(a, m) for m in msgs) and unchanged(maxVBal, maxVal)


def SafeFor(b, v, Q):
    Q1b = {m for m in msgs if m.type == "1b" and m.acc in Q and m.bal == b}
    Q1bv = {m for m in Q1b if m.mbal >= 0}
    return (all(any(m.acc == a for m in Q1b) for a in Q)
            and (Q1bv == set() or any(m.mval == v and all(m.mbal >= mm.mbal for mm in Q1bv) for m in Q1bv)))


def Phase2a(b, v):
    return (not any(m.type == "2a" and m.bal == b for m in msgs)
            and any(SafeFor(b, v, Q) for Q in Quorum)
            and Send({"type": "2a", "bal": b, "val": v})
            and unchanged(maxBal, maxVBal, maxVal))


def Accept(a, m):
    return (m.type == "2a"
            and m.bal >= maxBal[a]
            and maxBal_next == {**maxBal, a: m.bal}
            and maxVBal_next == {**maxVBal, a: m.bal}
            and maxVal_next == {**maxVal, a: m.val}
            and Send({"type": "2b", "acc": a, "bal": m.bal, "val": m.val}))


def Phase2b(a):
    return any(Accept(a, m) for m in msgs)


def Next():
    return (any(Phase1a(b) or any(Phase2a(b, v) for v in Value) for b in Ballot)
            or any(Phase1b(a) or Phase2b(a) for a in Acceptor))


def Spec():
    return Init() and always(step(Next(), vars_))


votes = {a: {(m.bal, m.val) for m in {mm for mm in msgs if mm.type == "2b" and mm.acc == a}}
         for a in Acceptor}

V = instance("Voting")


def Inv1():
    return TypeOK()


def Inv2():
    return all(maxBal[a] >= maxVBal[a] for a in Acceptor)


def Inv3():
    return all(maxVal[a] == None_ if maxVBal[a] == -1 else (maxVBal[a], maxVal[a]) in votes[a]
               for a in Acceptor)


def Inv4():
    return all(implies(m.type == "1b", maxBal[m.acc] >= m.bal
                       and implies(m.mbal >= 0, (m.mbal, m.mval) in votes[m.acc]))
               and implies(m.type == "2a", any(V.ShowsSafeAt(Q, m.bal, m.val) for Q in Quorum)
                           and all(implies(mm.type == "2a" and mm.bal == m.bal, mm.val == m.val) for mm in msgs))
               and implies(m.type == "2b", maxVBal[m.acc] >= m.bal
                           and any(mm.type == "2a" and mm.bal == m.bal and mm.val == m.val for mm in msgs))
               for m in msgs)


def Inv():
    return Inv1() and Inv2() and Inv3() and Inv4()
